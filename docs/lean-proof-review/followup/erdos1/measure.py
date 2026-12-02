"""Estimate the kernel work for a proposed subset-sum search chunk."""

RANK_BOUNDS = {
    148: (0, 18, 54, 78, 107, 129, 141, 145, 147),
    149: (0, 15, 48, 71, 99, 123, 137, 143, 146),
}


def free_mask(values):
    available = (1 << 2901) - 1 - (1 << 1450)
    for value in values:
        available &= (available << value) & (available >> value)
    return available


def count_states(bounds, prefix):
    counts = [0] * 9

    def visit(remaining, upper, available):
        counts[remaining] += 1
        interval = (1 << upper) - (1 << min(upper, bounds[remaining]))
        candidates = (available >> 1450) & interval
        if remaining == 1:
            if candidates:
                raise ValueError("Surviving nine-element candidate")
            return

        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            value = bit.bit_length() - 1
            next_mask = available & (available << value) & (available >> value)
            visit(remaining - 1, value, next_mask)

    visit(9 - len(prefix), prefix[-1], free_mask(prefix))
    return counts
