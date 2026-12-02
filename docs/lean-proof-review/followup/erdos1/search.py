"""Generate a split exhaustive search whose cases Lean checks independently."""

import argparse
from pathlib import Path

from measure import RANK_BOUNDS, count_states, free_mask


def write_certificate(maximum, work_limit):
    bounds = RANK_BOUNDS[maximum]
    pieces = [
        "import Engine",
        "namespace Erd1Engine",
        f"namespace Scan{maximum}",
        "open Finset",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 0",
        "def bd : ℕ → ℕ\n"
        + "\n".join(f"  | {j} => {bounds[j]}" for j in range(1, 9))
        + "\n  | _ => 0",
    ]

    def reject(prefix, available):
        remaining = 9 - len(prefix)
        upper = prefix[-1]
        name = "reject_" + "_".join(map(str, prefix))
        statement = (
            f"{{A : Finset ℕ}} (c : Ctx A {maximum} bd) : "
            f"¬ St A {remaining} {upper} {hex(available)}"
        )
        small_enough = remaining <= 4 and (
            remaining <= 3 or sum(count_states(bounds, prefix)) <= work_limit
        )
        if small_enough:
            limits = " ".join(str(1 << x) for x in bounds[1 : remaining + 1])
            pieces.append(
                f"def {name}_check : Holds (k{remaining} {limits} {1 << upper} "
                f"{hex(available)} false = false) := ⟨by decide +kernel⟩\n"
                f"theorem {name} {statement} :=\n"
                f"  fun h => Bool.false_ne_true ({name}_check.out.symm.trans "
                f"(k{remaining}_complete c {upper} _ h false))"
            )
            return name

        alternatives = []
        for value in range(bounds[remaining], upper):
            if (available >> (1450 + value)) & 1:
                next_mask = available & (available << value) & (available >> value)
                child = reject(prefix + [value], next_mask)
                alternatives.append(f"  · exact {child} c hs")
            else:
                alternatives.append("  · exact Bool.false_ne_true (show false = true from hf)")
        pieces.append(
            f"theorem {name} {statement} := by\n"
            "  intro h\n"
            "  obtain ⟨a, hl, hu, hf, hs⟩ := st_step c (by decide) h\n"
            f"  change {bounds[remaining]} ≤ a at hl\n"
            "  interval_cases a\n" + "\n".join(alternatives)
        )
        return name

    root = reject([maximum], free_mask([maximum]))
    pieces.extend(
        [
            f"theorem exclude {{A : Finset ℕ}} (c : Ctx A {maximum} bd) "
            f"(ha : {maximum} ∈ A) : False := {root} c (st_start c ha)",
            f"end Scan{maximum}",
            "end Erd1Engine",
            f"#print axioms Erd1Engine.Scan{maximum}.exclude",
        ]
    )
    output = Path(__file__).with_name(f"Search{maximum}.lean")
    output.write_text("\n\n".join(pieces) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", choices=RANK_BOUNDS, type=int)
    parser.add_argument("work_limit", default=2200, nargs="?", type=int)
    args = parser.parse_args()
    write_certificate(args.maximum, args.work_limit)
