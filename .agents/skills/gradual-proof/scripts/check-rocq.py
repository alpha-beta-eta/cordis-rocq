#!/usr/bin/env python3
"""Check the Rocq profile with a real compiler. Keep all mutations in a temp directory."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage-check", required=True, type=Path)
    args = parser.parse_args()
    checker = args.stage_check.resolve()
    templates = Path(__file__).resolve().parent.parent / "templates"
    with tempfile.TemporaryDirectory(prefix="gradual-proof-rocq-") as temp:
        work = Path(temp)
        for name in ("stage.v", "stage-rocq.toml", "rocq-witness.ml"):
            shutil.copyfile(templates / name, work / name)
        config = work / "stage-rocq.toml"
        source = work / "stage.v"
        original_config = config.read_text()
        original_source = source.read_text()

        def check(name, accepted, fragment, calibration=False):
            command = [str(checker), str(config), "--out", str(work / name)]
            if calibration:
                command.append("--positive-only")
            result = subprocess.run(command, capture_output=True, text=True, timeout=120)
            output = result.stdout + result.stderr
            if (result.returncode == 0) != accepted or fragment not in output:
                raise AssertionError(f"{name}: unexpected result\n{output}")
            if source.read_text() != current_source:
                raise AssertionError(f"{name}: the checker changed the positive source")
            print(f"{name}: passed")

        current_source = original_source
        check("calibration", True, "POSITIVE ONLY", calibration=True)
        check("acceptance", True, "ACCEPTED")
        for name, replacement, diagnostic in (
            ("syntax-is-not-proof", "Add => ) | Clear => 0 end;", "Syntax error"),
            ("name-is-not-proof", "Add => missing_target | Clear => 0 end;",
             "was not found in the current environment"),
        ):
            config.write_text(original_config.replace(
                'new = "Add => count s | Clear => 0 end;"', f'new = "{replacement}"'))
            check(name, False, diagnostic)
        config.write_text(original_config.replace(
            'witness = "ocamlc ', 'witness = "false && ocamlc '))
        check("failed-witness", False, "the executable witness failed")
        config.write_text(original_config)
        current_source = original_source.replace(
            "Proof. reflexivity. Qed.", "Proof. reflexivity. Abort.", 1)
        source.write_text(current_source)
        check("unfinished-proof", False, "escape hatches in the positive source")
    print("Rocq profile checks passed")


if __name__ == "__main__":
    main()
