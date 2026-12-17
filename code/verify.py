"""Reproduce the finite verifications in the paper with the Python standard library."""
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later.")
if not __debug__:
    raise SystemExit("These checks require assertions. Disable -O and PYTHONOPTIMIZE.")
sys.dont_write_bytecode = True

import examples
import gains
import grandparents
import limits
import same_width


def verify():
    examples.check()
    gains.check_gn_automaton()
    same_width.check_two()
    grandparents.check()
    gains.check_short()
    gains.check_word()
    same_width.check_carry_rules()
    same_width.check_three()
    same_width.check_four()
    limits.check()
    print("All finite checks passed.")


if __name__ == "__main__":
    verify()
