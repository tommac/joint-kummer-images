module
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The finite counting step of a Kummer density calculation.
No hypothesis about the existence of a Galois representation or the
equidistribution of its Frobenius elements is asserted here.
-/
@[expose] public section
namespace RankCount
variable {V : Type*} [AddCommGroup V]

/-- The fixed point obstruction subgroup. -/
def obstruction (g : V →+ V) : AddSubgroup V := (AddMonoidHom.id V - g).range

theorem fixed_iff (g : V →+ V) (t : V) :
    (∃ x, g x + t = x) ↔ t ∈ obstruction g := by
  rw [obstruction, AddMonoidHom.mem_range]
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
  exact exists_congr fun x => by rw [sub_eq_iff_eq_add, add_comm t, eq_comm]

def Pass (g : V →+ V) (r : ℕ) :=
  {t : Fin r → V // ∀ i, ∃ x, g x + t i = x}

theorem pass_count (g : V →+ V) (r : ℕ) :
    Nat.card (Pass g r) = Nat.card (obstruction g) ^ r := by
  let e : Pass g r ≃ (Fin r → obstruction g) :=
    { toFun := fun t i => ⟨t.val i, (fixed_iff g _).mp (t.property i)⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (fixed_iff g _).mpr (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- Cross-multiplied counting identity for a single Frobenius fibre. -/
theorem fibre (g : V →+ V) (r : ℕ) :
    Nat.card (Fin r → V) =
      Nat.card (V ⧸ obstruction g) ^ r * Nat.card (Pass g r) := by
  rw [pass_count, Nat.card_fun, Nat.card_fin, ← mul_pow,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

/-- Group together any finite collection of fibres with the same cokernel size. -/
theorem aggregate {I : Type*} [Fintype I] (g : I → V →+ V)
    (r q : ℕ) (h : ∀ i, Nat.card (V ⧸ obstruction (g i)) = q) :
    Fintype.card I * Nat.card (Fin r → V) =
      q ^ r * ∑ i, Nat.card (Pass (g i) r) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ _i : I, Nat.card (Fin r → V) := by simp
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [fibre (g i) r, h i]

theorem cyclic_case (g : V →+ V) (k r : ℕ)
    (h : Nat.card (V ⧸ obstruction g) = 23 ^ k) :
    Nat.card (Fin r → V) = 23 ^ (k * r) * Nat.card (Pass g r) := by
  rw [fibre g r, h, pow_mul]

theorem unique_rank {q r s : ℕ} (hq : 2 ≤ q) (he : q ^ r = q ^ s) : r = s :=
  Nat.pow_right_injective hq he

theorem rank_threshold {r b : ℕ} :
    23 ^ r ≤ 23 ^ b ↔ r ≤ b := Nat.pow_le_pow_iff_right (by decide)

theorem twist_product (r s k : ℕ) :
    23 ^ (k * (r + s)) = 23 ^ (k * r) * 23 ^ (k * s) := by
  rw [Nat.mul_add, pow_add]

/-- Sah's cocycle identity before inverting the central scalar minus one. -/
theorem central_cocycle {G : Type*} [Mul G] (a : G → V →+ V)
    (c : G → V) (coc : ∀ x y, c (x * y) = c x + a x (c y))
    (z : G) (central : ∀ g, z * g = g * z) (g : G) :
    a z (c g) - c g = a g (c z) - c z := by
  have h := coc z g
  rw [central, coc g z] at h
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← h, add_comm]


/-- A subgroup invariant under all four matrix units is a product. -/
theorem matrix_units (W : AddSubgroup (V × V))
    (first : ∀ x y : V, (x,y) ∈ W → (x,0) ∈ W)
    (swap : ∀ x y : V, (x,y) ∈ W → (y,x) ∈ W) (x y : V) :
    (x,y) ∈ W ↔ (x,0) ∈ W ∧ (y,0) ∈ W := by
  constructor
  · intro h
    exact ⟨first x y h, first y x (swap x y h)⟩
  · rintro ⟨hx, hy⟩
    simpa using W.add_mem hx (swap y 0 hy)

/-- A separating row space fills both coordinates, provided that
    proper subgroups of the dual have nonzero annihilators. -/
theorem full_evaluation {S : Type*} [Zero S] {R : Type*} [Zero R]
    (ev : V → S → R) (W : AddSubgroup (V × V))
    (first : ∀ x y : V, (x,y) ∈ W → (x,0) ∈ W)
    (swap : ∀ x y : V, (x,y) ∈ W → (y,x) ∈ W)
    (duality : ∀ U : AddSubgroup V, U ≠ ⊤ →
      ∃ s : S, s ≠ 0 ∧ ∀ x ∈ U, ev x s = 0)
    (separates : ∀ s : S, s ≠ 0 → ∃ x y : V, (x,y) ∈ W ∧
      (ev x s ≠ 0 ∨ ev y s ≠ 0)) :
    W = ⊤ := by
  let U : AddSubgroup V :=
    { carrier := {x | (x, (0 : V)) ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := by
        intro x y hx hy
        change (x, (0 : V)) ∈ W at hx
        change (y, (0 : V)) ∈ W at hy
        change (x+y, (0 : V)) ∈ W
        simpa using W.add_mem hx hy
      neg_mem' := by
        intro x hx
        change (x, (0 : V)) ∈ W at hx
        change (-x, (0 : V)) ∈ W
        simpa using W.neg_mem hx }
  have hu : U = ⊤ := by
    by_contra h
    obtain ⟨s, hs, kill⟩ := duality U h
    obtain ⟨x, y, hxy, hn⟩ := separates s hs
    obtain ⟨hx, hy⟩ := (matrix_units W first swap x y).mp hxy
    exact hn.elim (fun h' => h' (kill x hx)) (fun h' => h' (kill y hy))
  have all_mem : ∀ x : V, (x,0) ∈ W := by
    intro x
    change x ∈ U
    rw [hu]
    trivial
  apply top_unique
  rintro ⟨x,y⟩ _
  exact (matrix_units W first swap x y).mpr ⟨all_mem x, all_mem y⟩

/-- The arithmetic identity in the ratio of two zero-localization densities. -/
theorem ratio_cardinality {S : Type*} [AddCommGroup S] (M : AddSubgroup S)
    (r k : ℕ) (size : Nat.card M = 23 ^ (k*r)) :
    Nat.card S = Nat.card (S ⧸ M) * 23 ^ (k*r) := by
  rw [← size, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup M]

end RankCount
