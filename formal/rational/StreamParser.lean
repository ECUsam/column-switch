import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-! In-place relabelling of a finite random-word stream. A successful
read returns a value and leaves a suffix. Replacing the value and an
equal-length suffix preserves the length and is reversible. The API
also records that a successful read is stable under stream extension. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream

structure Parser (X A : Type) where
  read : List X → Option (A × List X)
  put : List X → A → List X → List X
  edit : ∀ {xs a ys}, read xs = some (a,ys) → ∀ b zs, zs.length = ys.length →
    read (put xs b zs) = some (b,zs) ∧
    (put xs b zs).length = xs.length ∧ put (put xs b zs) a ys = xs
  extend : ∀ {xs a ys}, read xs = some (a,ys) → ∀ zs,
    read (xs ++ zs) = some (a,ys ++ zs)

namespace Parser
variable {X A B : Type}

def empty (X A : Type) : Parser X A where
  read _ := none
  put xs _ _ := xs
  edit h := by cases h
  extend h := by cases h

def unit (X : Type) : Parser X Unit where
  read xs := some ((),xs)
  put _ _ ys := ys
  edit h b zs hz := by cases h; exact ⟨rfl,hz,rfl⟩
  extend h zs := by cases h; rfl

/-- Ignore an independent part of a word, retaining it on relabelling. -/
def one {C : Type} (e : X ≃ A × C) : Parser X A where
  read
    | [] => none
    | x :: xs => some ((e x).1,xs)
  put
    | [], _, _ => []
    | x :: _, b, ys => e.symm (b,(e x).2) :: ys
  edit {xs a ys} h b zs hz := by
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases h
      simp [hz]
  extend {xs a ys} h zs := by cases xs <;> cases h; rfl

def map (p : Parser X A) (e : A ≃ B) : Parser X B where
  read xs := (p.read xs).map (fun t => (e t.1,t.2))
  put xs b ys := p.put xs (e.symm b) ys
  edit {xs a ys} h b zs hz := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some t =>
      obtain ⟨u,v⟩ := t
      simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨read,len,back⟩ := p.edit hx (e.symm b) zs hz
      simp [read,len,back]
  extend {xs a ys} h zs := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some t =>
      obtain ⟨u,v⟩ := t
      simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [p.extend hx zs]

/-- Sequential composition consumes one common stream, including the
case where the starting offset of the second parser depends on retries. -/
def pair (p : Parser X A) (q : Parser X B) : Parser X (A × B) where
  read xs := (p.read xs).bind fun s => (q.read s.2).map (fun t => ((s.1,t.1),t.2))
  put xs b zs :=
    match p.read xs with
    | none => xs
    | some (_,ys) => p.put xs b.1 (q.put ys b.2 zs)
  edit {xs a ys} h b zs hz := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some s =>
      obtain ⟨u,v⟩ := s
      cases hy : q.read v with
      | none => simp [hx,hy] at h
      | some t =>
        obtain ⟨y,z⟩ := t
        simp only [hx,Option.bind_some,hy,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨r₂,l₂,b₂⟩ := q.edit hy b.2 zs hz
        obtain ⟨r₁,l₁,b₁⟩ := p.edit hx b.1 _ l₂
        simp [r₁,r₂,l₁,b₂,b₁]
  extend {xs a ys} h zs := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some s =>
      obtain ⟨u,v⟩ := s
      cases hy : q.read v with
      | none => simp [hx,hy] at h
      | some t =>
        obtain ⟨y,z⟩ := t
        simp only [hx,Option.bind_some,hy,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [p.extend hx zs, q.extend hy zs]

/-- A failed guard retries on the remaining stream. No accepted value
is consulted when choosing the continuation. -/
def check (p : Parser X A) (ok : A → Prop) (q : Parser X {a // ok a}) :
    Parser X {a // ok a} where
  read xs := (p.read xs).bind fun s => if h : ok s.1 then some (⟨s.1,h⟩,s.2)
                                      else q.read s.2
  put xs b zs :=
    match p.read xs with
    | none => xs
    | some (u,v) => if ok u then p.put xs b.val zs else p.put xs u (q.put v b zs)
  edit {xs a ys} h b zs hz := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some s =>
      obtain ⟨u,v⟩ := s
      by_cases hu : ok u
      · simp only [hx,Option.bind_some,dite_eq_left hu,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨r₁,l₁,b₁⟩ := p.edit hx b.val zs hz
        simp [hu,r₁,b.property,l₁,b₁]
      · simp only [hx,Option.bind_some,dite_eq_right hu] at h
        obtain ⟨r₂,l₂,b₂⟩ := q.edit h b zs hz
        obtain ⟨r₁,l₁,b₁⟩ := p.edit hx u _ l₂
        simp [hu,r₁,r₂,l₁,b₂,b₁]
  extend {xs a ys} h zs := by
    cases hx : p.read xs with
    | none => simp [hx] at h
    | some s =>
      obtain ⟨u,v⟩ := s
      by_cases hu : ok u
      · simp only [hx,Option.bind_some,dite_eq_left hu,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [p.extend hx zs, hu]
      · simp only [hx,Option.bind_some,dite_eq_right hu] at h
        simp [p.extend hx zs,hu,q.extend h zs]

def retry (p : Parser X A) (ok : A → Prop) : ℕ → Parser X {a // ok a}
  | 0 => empty _ _
  | n + 1 => p.check ok (p.retry ok n)

def many (p : Parser X A) : (n : ℕ) → Parser X (Fin n → A)
  | 0 => (unit X).map ⟨fun _ i => Fin.elim0 i, fun _ => (),
      fun _ => rfl, fun _ => funext (fun i => Fin.elim0 i)⟩
  | n + 1 => (p.pair (p.many n)).map (Fin.consEquiv (fun _ => A))

end Parser
end RationalSwitch.Stream