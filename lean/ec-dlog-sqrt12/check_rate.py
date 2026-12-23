#!/usr/bin/env python3
"""Rebuild the two conditional supplements and audit their stated Lean declarations."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REV = "5450b53e5ddc75d46418fabb605edbf36bd0beb6"
SPEC_SHA = "6731d0928a5ed700c5df440bfaff1f1f008a01215cc57805467d3dd3a90c0a59"
RATE_SHA = "a16e734378a0333daf209981f33cfc92a7cacb485d6fd390491a93970b8f051f"
ROOTS = {
    "RateSqrtTwelve": {
        "SqrtTwelveRate." + decl
        for decl in (
            "dimension",
            "grouped_limit",
            "access",
            "Charges.total_le",
            "from_count",
            "Schedule.total_le",
            "exact_clock",
            "field_limit",
            "optimum",
            "below_four",
        )
    },
    "LocalTape": {
        "LocalTape." + decl
        for decl in (
            "local_run",
            "local_prefix",
            "local_halt",
            "replay",
            "return_home",
            "left_return",
            "buffer_return",
        )
    },
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


# This command checks every kernel declaration in the local modules, including
# private and generated declarations. BothChecks is generated below.
AUDIT_SOURCE = """import BothChecks
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean

set_option maxHeartbeats 100000000 in
run_elab do
  let names := ["ECIdentity.Rate", "RateSqrtTwelve", "LocalTape", "AgainstV1"]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for h in env.header.modules, data in env.header.moduleData do
    let mod := h.module.toString
    unless names.contains mod do continue
    let mut n := 0
    for entry in data.constants do
      if let .axiomInfo a := entry then throwError "Unexpected axiom {a.name}"
      if let .thmInfo _ := entry then n := n + 1
      for ax in ← collectAxioms entry.name do
        unless allowed.contains ax do
          throwError "Unexpected dependency {ax} in {entry.name}"
    unless n > 0 do throwError "Missing theorems in {mod}"
    logInfo m!"Audit {mod} {data.constants.size} constants {n} theorem entries"
"""


def audit(stem, result):
    reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]+)\]", result)
    for name, group in reports:
        extras = {x.strip() for x in group.split(",")} - ALLOWED
        if extras:
            raise SystemExit(f"Unexpected axioms for {name} {sorted(extras)}")
    if stem in ROOTS:
        expected = ROOTS[stem]
        if {name for name, _ in reports} != expected or len(reports) != len(expected):
            raise SystemExit("Unexpected declarations\n" + result)
        print(result.rstrip(), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "packages", type=Path, help="directory containing mathlib and its sibling packages"
    )
    ap.add_argument(
        "--fresh",
        action="store_true",
        help="also replay all imports from an empty Lean environment",
    )
    ap.add_argument(
        "--v1-objects",
        type=Path,
        help="also check the statements against the v1 Lean build, including ECSolve/Specification.lean",
    )
    ap.add_argument(
        "--audit-all",
        action="store_true",
        help="run collectAxioms on every local kernel declaration",
    )
    args = ap.parse_args()
    pk = args.packages.resolve()
    paths = sorted(pk.glob("*/.lake/build/lib/lean"))
    if not (pk / "mathlib/.lake/build/lib/lean").is_dir():
        raise SystemExit("Missing Mathlib object directory")
    if (pk / "mathlib/.git").exists():
        git = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=pk / "mathlib", text=True
        ).strip()
        if git != REV:
            raise SystemExit("Unexpected Mathlib revision " + git)
        print("Mathlib", git, flush=True)
    else:
        print("No Git metadata. Confirm Mathlib revision independently.", flush=True)
    if args.v1_objects is not None:
        v1 = args.v1_objects.resolve()
        spec = v1 / "ECSolve/Specification.lean"
        if not spec.is_file() or not spec.with_suffix(".olean").is_file():
            raise SystemExit("Missing v1 source or object for ECSolve.Specification")
        if sha256(spec.read_bytes()).hexdigest() != SPEC_SHA:
            raise SystemExit("Unexpected v1 specification source")
        print("ECSolve.Specification SHA-256", SPEC_SHA, flush=True)
        paths.insert(0, v1)
        ROOTS["AgainstV1"] = {
            "SqrtTwelveInterface.rate_at_v1",
            "SqrtTwelveInterface.halts_at_v1",
        }
    src = HERE / "ECIdentity/Rate.lean"
    if not src.is_file():
        src = HERE.parents[2] / "formal/ECIdentity/Rate.lean"
    if sha256(src.read_bytes()).hexdigest() != RATE_SHA:
        raise SystemExit("Unexpected source digest for ECIdentity.Rate")
    print("ECIdentity.Rate SHA-256", RATE_SHA, flush=True)
    with tempfile.TemporaryDirectory(prefix="sqrt12-clock-") as folder:
        temp = Path(folder)
        (temp / "ECIdentity").mkdir()
        # Lean resolves ECIdentity as one namespace directory. The v1
        # specification transitively imports other objects in this directory.
        if args.v1_objects is not None:
            for path in (v1 / "ECIdentity").glob("*.olean"):
                if path.name != "Rate.olean":
                    shutil.copyfile(path, temp / "ECIdentity" / path.name)
        shutil.copyfile(src, temp / "ECIdentity/Rate.lean")
        for stem in ROOTS:
            file = stem + ".lean"
            shutil.copyfile(HERE / file, temp / file)
            print(stem, "SHA-256", sha256((temp / file).read_bytes()).hexdigest(), flush=True)
        (temp / "BothChecks.lean").write_text(
            "".join("import " + key + "\n" for key in ROOTS), encoding="ascii"
        )
        (temp / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n", encoding="ascii")
        env = dict(
            os.environ, LEAN_PATH=os.pathsep.join(map(str, [temp, *paths])), LEAN_NUM_THREADS="1"
        )

        def run(*cmd):
            proc = subprocess.run(
                cmd, cwd=temp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
            )
            if proc.returncode:
                raise SystemExit(proc.stdout or f"{cmd[0]} exited with {proc.returncode}")
            return proc.stdout

        version = run("lean", "--version").strip()
        if "version 4.30.0-rc2," not in version:
            raise SystemExit("Unexpected Lean toolchain")
        print(version, flush=True)
        for stem in ("ECIdentity/Rate", *ROOTS, "BothChecks"):
            result = run("lean", "-DwarningAsError=true", "-o", stem + ".olean", stem + ".lean")
            audit(stem, result)
        if args.audit_all:
            (temp / "AuditSupplements.lean").write_text(AUDIT_SOURCE, encoding="utf-8")
            audit_log = run("lean", "-DwarningAsError=true", "AuditSupplements.lean")
            lines = sorted(audit_log.splitlines())
            names = {row.split()[1] for row in lines if row.startswith("Audit ")}
            if names != {"ECIdentity.Rate", *ROOTS} or len(lines) != len(names):
                raise SystemExit("Unexpected kernel audit output\n" + audit_log)
            print("\n".join(lines), flush=True)
        checker = str(Path(run("lean", "--print-prefix").strip()) / "bin/leanchecker")
        result = run(checker, "--verbose", "ECIdentity.Rate", *ROOTS, "BothChecks")
        replayed = {"replaying " + name for name in ("ECIdentity.Rate", *ROOTS, "BothChecks")}
        if set(result.splitlines()) != replayed:
            raise SystemExit("Unexpected replay output\n" + result)
        print(result.strip(), flush=True)
        if args.fresh:
            replay = run(checker, "--verbose", "--fresh", "BothChecks")
            if replay.strip() != "replaying BothChecks with --fresh":
                raise SystemExit(replay)
            print(replay.strip(), flush=True)
        print(
            "PASS  The clock assumes the cost bounds. Tape locality assumes the head stays in the window.",
            flush=True,
        )


if __name__ == "__main__":
    main()
