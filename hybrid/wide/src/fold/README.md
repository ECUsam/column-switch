# Folding kernels

[fold.rs](../fold.rs) fixes the coordinate order and dispatches the arithmetic. With AVX2 enabled on x86-64, [packed.rs](packed.rs) handles the geometric mask and multilinear folds. The scalar direction routine in the parent module provides the reference calculation.
