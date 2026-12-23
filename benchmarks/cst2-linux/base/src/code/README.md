# Generator rows

The parent module [code.rs](../code.rs) defines the mother code. [sampled.rs](sampled.rs) evaluates queried rows without materializing the entire word. [adjoint.rs](adjoint.rs) combines queried rows for the paired code. The scalar and vectorized paths share the field representation in [field.rs](../field.rs).
