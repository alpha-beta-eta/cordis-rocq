# SPDX-License-Identifier: MPL-2.0
# Example target for the gradual-proof skill. It is small on purpose:
# it has a core mechanism (batch delivery), a fast path (`dirty`), and a statistic (`flushed`).


class Batcher:
    """Collect items. Deliver a batch when it reaches `size` items, or when the caller flushes."""

    def __init__(self, size):
        self.size = size
        self.items = []
        self.flushed = 0
        self.dirty = False

    def add(self, item):
        self.items.append(item)
        self.dirty = True
        if len(self.items) >= self.size:
            return self.flush()
        return []

    def flush(self):
        # Fast path: nothing was added since the last flush.
        if not self.dirty:
            return []
        batch = self.items
        self.items = []
        self.dirty = False
        self.flushed += 1
        return batch
