# Saturating counter

The counter samples its inputs on the rising edge of `clk`. Active-low synchronous reset clears `count` to zero. `clear` also clears `count` and takes priority over `enable`.

With reset inactive and `clear` low, the counter increments once on each enabled clock edge until `count` reaches 7. The counter holds its value at the limit and while `enable` is low. `at_limit` is high exactly when `count` equals 7.

`step_counter` owns the count update and exposes the registered value to `counter_top`. The top module exposes that count and computes the limit flag from it.
