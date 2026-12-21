import GeoTables
import TensorProfile

/-! Discharge the arithmetic in every tensor setup proof over either
quadratic Bear field. The only certificate per family member is now
the local exposure, including the cover by the support of a witness. -/
noncomputable section
namespace CST2.GeoSetup
open TensorCover TensorSetup DenseRows
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

variable {Ω F : Type} [Fintype Ω] [Field F] [Fintype F]

def Bear (q : ℕ) := q = 2013265921^2 ∨ q = 2130706433^2

theorem large {q : ℕ} (hq : Bear q) : 2530 < q := by
  rcases hq with rfl|rfl <;> decide

structure Local (p : Table) (e : Ω → Prop) where
  test : ℕ → Ω → Prop
  cover : ∀ w, e w → ∃ i ∈ slots p, test i w
  showAt : ∀ i ∈ slots p, SetupExposure.Exposure p i (test i)

def certify {p : Table} {e : Ω → Prop} (hq : Bear p.q)
    (c : Checked p) (w : Local p e) : SetupExposure.Proof p e :=
  ⟨lt_trans (by decide : 1 < 2530) (large hq),c,w.test,w.cover,w.showAt⟩

variable (A : Matrices Ω F)
abbrev scalar {n k : ℕ} (G : Ω → Fin n → Fin k → F) (b Z : ℕ) :=
  Local (parameters (Fintype.card F) b k n 1 Z) (fun w => ¬zeroCap (G w) Z)

abbrev triple {n k : ℕ} (G : Ω → Fin n → Fin k → F) (Z D : ℕ) :=
  Local (parameters (Fintype.card F) 16 k n 2 D)
    (fun w => zeroCap (G w) Z ∧ ¬scoreCap (G w) D)

structure Diagonal where
  first : scalar A.head 8 19456
  second : scalar A.mid 8 2432
  third : scalar A.last 8 304

structure Full where
  first : scalar A.head 16 18432
  second : scalar A.mid 16 2432
  third : scalar A.last 16 304
  firstScore : triple A.head 18432 39936
  secondScore : triple A.mid 2432 5120
  thirdScore : triple A.last 304 640

def swift (q : Bear (Fintype.card F)) (c : Diagonal A) : Swift A :=
  ⟨certify q (GeoTables.swiftHead q) c.first,
   certify q (GeoTables.swiftMid q) c.second,
   certify q (GeoTables.swiftLast q) c.third⟩

def dense (q : Bear (Fintype.card F)) (c : Full A) : Dense A :=
  ⟨⟨certify q (GeoTables.denseHead q) c.first,
    certify q (GeoTables.scoreHead q) c.firstScore⟩,
   ⟨certify q (GeoTables.denseMid q) c.second,
    certify q (GeoTables.scoreMid q) c.secondScore⟩,
   ⟨certify q (GeoTables.denseLast q) c.third,
    certify q (GeoTables.scoreLast q) c.thirdScore⟩⟩

open TensorProfile
def Witness : Family → Type
  | .swift => Diagonal A
  | .dense => Full A

def evidence (q : Bear (Fintype.card F)) : (u : Family) → Witness A u → Evidence A u
  | .swift, c => swift A q c
  | .dense, c => dense A q c

theorem lists (q : Bear (Fintype.card F)) (p : ℕ) (u : Family) (c : Witness A u)
    (w : Ω) (h : ¬SetupUnion.bad (events A p u (evidence A q u c)) w) : Lists A p u w :=
  TensorProfile.lists A p u _ w h

end CST2.GeoSetup
#print axioms CST2.GeoSetup.large
#print axioms CST2.GeoSetup.lists
