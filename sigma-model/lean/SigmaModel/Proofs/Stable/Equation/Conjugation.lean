module

public import SigmaModel.Statements.Stable.PDE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The finite exponential conjugation in `RotorPDE`, L6457–L6461. -/

public section

open MvPolynomial

namespace SigmaModel

private noncomputable def eulerEnd {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) → ℝ) : Module.End ℝ (RotorPoly V d) :=
  ∑ j, LinearMap.mulLeft ℝ (X j + C (a j)) * rotorPartial j

private theorem eulerEnd_apply {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) : eulerEnd a p = rotorEuler a p := by
  simp only [eulerEnd, rotorEuler, LinearMap.sum_apply, Module.End.mul_apply,
    LinearMap.mulLeft_apply]

private theorem partial_commute {V : Type*} {d : ℕ} (i j : V × Fin (d + 1)) :
    Commute (rotorPartial i) (rotorPartial j) := by
  classical
  change rotorPartial i * rotorPartial j = rotorPartial j * rotorPartial i
  apply LinearMap.ext
  intro p
  apply MvPolynomial.ext
  intro m
  change (pderiv i (pderiv j p)).coeff m = (pderiv j (pderiv i p)).coeff m
  simp only [coeff_pderiv,
    Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m]
    ring

private theorem partial_euler {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) → ℝ) (i : V × Fin (d + 1)) :
    rotorPartial i * eulerEnd a = eulerEnd a * rotorPartial i + rotorPartial i := by
  classical
  apply LinearMap.ext
  intro p
  have hc (j : V × Fin (d + 1)) :
      pderiv i (pderiv j p) = pderiv j (pderiv i p) :=
    LinearMap.congr_fun (partial_commute i j).eq p
  have hx (j : V × Fin (d + 1)) :
      pderiv i (X j + C (a j) : RotorPoly V d) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp
    · simp [h, map_add]
  simp only [Module.End.mul_apply, LinearMap.add_apply, eulerEnd_apply, rotorEuler,
    rotorPartial, Derivation.coeFn_coe, map_sum, pderiv_mul, hc, hx,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact add_comm _ _

private noncomputable def quadraticPartials {V : Type*} (d : ℕ) :
    Submodule ℝ (Module.End ℝ (RotorPoly V d)) :=
  Submodule.span ℝ (Set.range fun jk : (V × Fin (d + 1)) × (V × Fin (d + 1)) =>
    rotorPartial jk.1 * rotorPartial jk.2)

private theorem partial_mul_mem {V : Type*} {d : ℕ} (i j : V × Fin (d + 1)) :
    rotorPartial i * rotorPartial j ∈ quadraticPartials d :=
  Submodule.subset_span ⟨(i, j), rfl⟩

private theorem bond_mem {V : Type*} {d : ℕ} (i j : V) :
    rotorBondDeriv d i j ∈ quadraticPartials d := by
  apply Submodule.sub_mem _ (partial_mul_mem _ _)
  exact Submodule.sum_mem _ fun _ _ => partial_mul_mem _ _

private theorem deformation_mem {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (δ t : ℝ) : g.deformationOp d δ t ∈ quadraticPartials d := by
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    simp only [rotorAxisDeriv, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => partial_mul_mem _ _
  · apply Submodule.smul_mem
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (bond_mem _ _)

private theorem waveSum_mem {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ) :
    (∑ i, (N i : ℝ) • rotorBondDeriv d i i) ∈ quadraticPartials d :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (bond_mem _ _)

private theorem quadratic_commute {V : Type*} {d : ℕ}
    {D B : Module.End ℝ (RotorPoly V d)} (hD : D ∈ quadraticPartials d)
    (hB : B ∈ quadraticPartials d) : Commute D B := by
  have hp (i : V × Fin (d + 1)) : Commute (rotorPartial i) B := by
    induction hB using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨j, k⟩, rfl⟩ := hb
      exact (partial_commute i j).mul_right (partial_commute i k)
    | zero => exact Commute.zero_right _
    | add b c _ _ hb hc => exact hb.add_right hc
    | smul r b _ hb => exact hb.smul_right r
  induction hD using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hb
    exact (hp i).mul_left (hp j)
  | zero => exact Commute.zero_left _
  | add b c _ _ hb hc => exact hb.add_left hc
  | smul r b _ hb => exact hb.smul_left r

private noncomputable def eulerCommutator {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E : Module.End ℝ M) : Module.End ℝ (Module.End ℝ M) :=
  LinearMap.mulRight ℝ E - LinearMap.mulLeft ℝ E

private theorem eulerCommutator_apply {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E D : Module.End ℝ M) : eulerCommutator E D = D * E - E * D := rfl

private theorem eulerCommutator_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E D B : Module.End ℝ M) :
    eulerCommutator E (D * B) = D * eulerCommutator E B + eulerCommutator E D * B := by
  simp only [eulerCommutator_apply, mul_sub, sub_mul, mul_assoc]
  abel

private theorem quadratic_euler {V : Type*} [Fintype V] {d : ℕ} (a : V × Fin (d + 1) → ℝ)
    {D : Module.End ℝ (RotorPoly V d)} (hD : D ∈ quadraticPartials d) :
    eulerCommutator (eulerEnd a) D = (2 : ℝ) • D := by
  have hp (i : V × Fin (d + 1)) :
      eulerCommutator (eulerEnd a) (rotorPartial i) = rotorPartial i := by
    rw [eulerCommutator_apply, partial_euler, add_sub_cancel_left]
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hD
    rw [eulerCommutator_mul, hp, hp, two_smul]
  | zero => simp
  | add b c _ _ hb hc => simp only [map_add, hb, hc, smul_add]
  | smul r b _ hb => rw [map_smul, hb, smul_comm]

private theorem partial_lowers {V : Type*} {d : ℕ}
    (j : V × Fin (d + 1)) (p : RotorPoly V d) (hp : rotorPartial j p ≠ 0) :
    (rotorPartial j p).totalDegree < p.totalDegree := by
  have h (m : V × Fin (d + 1) →₀ ℕ) (hm : m ∈ (rotorPartial j p).support) :
      (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    have hm' : m + Finsupp.single j 1 ∈ p.support := by
      rw [mem_support_iff] at hm ⊢
      change (pderiv j p).coeff m ≠ 0 at hm
      rw [coeff_pderiv] at hm
      exact left_ne_zero_of_mul hm
    have hd := le_totalDegree hm'
    rw [Finsupp.sum_add_index' (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)] at hd
    simpa [Finsupp.sum_single_index] using hd
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have hpos : 0 < p.totalDegree := by have := h m hm; omega
  change (rotorPartial j p).support.sup (fun m => m.sum fun _ e => e) < p.totalDegree
  apply lt_of_le_of_lt (Finset.sup_le (a := p.totalDegree - 1) fun m hm => ?_) (by omega)
  have := h m hm
  omega

private theorem quadratic_lowers {V : Type*} {d : ℕ}
    {D : Module.End ℝ (RotorPoly V d)} (hD : D ∈ quadraticPartials d) (p : RotorPoly V d)
    (hp : D p ≠ 0) : (D p).totalDegree < p.totalDegree := by
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hD
    exact (partial_lowers i (rotorPartial j p) hp).trans
      (partial_lowers j p (fun hz => hp (by simp [Module.End.mul_apply, hz])))
  | zero => exact (hp rfl).elim
  | add B D _ _ hB hD =>
    simp only [LinearMap.add_apply] at hp ⊢
    by_cases h₁ : B p = 0
    · rw [h₁, zero_add] at hp ⊢
      exact hD hp
    by_cases h₂ : D p = 0
    · rw [h₂, add_zero]
      exact hB h₁
    exact (totalDegree_add _ _).trans_lt (max_lt (hB h₁) (hD h₂))
  | smul r B _ hB =>
    simp only [LinearMap.smul_apply] at hp ⊢
    exact (totalDegree_smul_le _ _).trans_lt (hB fun hz => hp (by rw [hz, smul_zero]))

private theorem power_degree {V : Type*} {d : ℕ} {D : Module.End ℝ (RotorPoly V d)}
    (hD : D ∈ quadraticPartials d) (P : RotorPoly V d) (k : ℕ) (hk : (D ^ k) P ≠ 0) :
    ((D ^ k) P).totalDegree + k ≤ P.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply] at hk ⊢
    have hprev : (D ^ k) P ≠ 0 := fun hz => hk (by rw [hz, map_zero])
    have hl := quadratic_lowers hD ((D ^ k) P) hk
    have := ih hprev
    omega

private theorem power_cutoff {V : Type*} {d : ℕ} {D : Module.End ℝ (RotorPoly V d)}
    (hD : D ∈ quadraticPartials d) (P : RotorPoly V d) : (D ^ (P.totalDegree + 1)) P = 0 := by
  by_contra h
  have := power_degree hD P _ h
  omega

private theorem power_euler_commutator {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E D : Module.End ℝ M) (hD : eulerCommutator E D = (2 : ℝ) • D) (k : ℕ) :
    eulerCommutator E (D ^ k) = (2 * (k : ℝ)) • D ^ k := by
  induction k with
  | zero => simp [eulerCommutator_apply]
  | succ k ih =>
    simp only [pow_succ', eulerCommutator_mul, ih, hD, mul_smul_comm, smul_mul_assoc,
      ← add_smul, Nat.cast_succ, mul_add, mul_one]

private noncomputable def expCoeff (k : ℕ) : ℝ := (-1 : ℝ) ^ k / k.factorial

private theorem expCoeff_succ (k : ℕ) :
    expCoeff (k + 1) * (↑(k + 1) : ℝ) = -expCoeff k := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hk' : (↑(k + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [expCoeff, expCoeff, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

private theorem exp_weighted_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (D : Module.End ℝ M) (p : M) (m : ℕ) (hz : (D ^ (m + 1)) p = 0) :
    (∑ k ∈ Finset.range (m + 1), (expCoeff k * (k : ℝ)) • (D ^ k) p) =
      -D (∑ k ∈ Finset.range (m + 1), expCoeff k • (D ^ k) p) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, expCoeff_succ, pow_succ',
    Module.End.mul_apply, neg_smul]
  rw [map_sum, ← Finset.sum_neg_distrib, Finset.sum_range_succ]
  simp only [map_smul, pow_succ', Module.End.mul_apply] at hz ⊢
  rw [hz, smul_zero, neg_zero, add_zero]

private theorem weighted_wave_power {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E D B : Module.End ℝ M) (hD : eulerCommutator E D = (2 : ℝ) • D)
    (hBD : Commute B D) (p : M) (m : ℝ) (hp : (2 : ℝ) • B p = E p - m • p)
    (k : ℕ) :
    (2 : ℝ) • B ((D ^ k) p) =
      E ((D ^ k) p) - m • (D ^ k) p + (2 * (k : ℝ)) • (D ^ k) p := by
  have hE := LinearMap.congr_fun (power_euler_commutator E D hD k) p
  simp only [eulerCommutator_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply] at hE
  have hk := congrArg (fun q => (D ^ k) q) hp
  change (D ^ k) ((2 : ℝ) • B p) = (D ^ k) (E p - m • p) at hk
  simp only [map_smul, map_sub] at hk
  have hc := LinearMap.congr_fun (hBD.pow_right k).eq p
  simp only [Module.End.mul_apply] at hc
  rw [hc, hk, sub_eq_iff_eq_add.mp hE]
  abel

private theorem conjugate_finite {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E D B : Module.End ℝ M) (hD : eulerCommutator E D = (2 : ℝ) • D)
    (hBD : Commute B D) (p : M) (m : ℕ) (s : ℝ) (hp : (2 : ℝ) • B p = E p - s • p)
    (hz : (D ^ (m + 1)) p = 0) :
    let F := ∑ k ∈ Finset.range (m + 1), expCoeff k • (D ^ k) p
    D F + B F = (1 / 2 : ℝ) • (E F - s • F) := by
  let F := ∑ k ∈ Finset.range (m + 1), expCoeff k • (D ^ k) p
  have hs : (2 : ℝ) • B F =
      E F - s • F +
        (2 : ℝ) • ∑ k ∈ Finset.range (m + 1), (expCoeff k * (k : ℝ)) • (D ^ k) p := by
    dsimp only [F]
    simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, smul_comm (2 : ℝ) (expCoeff k),
      weighted_wave_power E D B hD hBD p s hp, smul_add, smul_sub, smul_comm (expCoeff k) s]
    congr 1
    simp only [smul_smul]
    congr 1
    ring
  rw [exp_weighted_sum D p m hz] at hs
  change D F + B F = _
  calc
    D F + B F = (1 / 2 : ℝ) • ((2 : ℝ) • B F + (2 : ℝ) • D F) := by module
    _ = (1 / 2 : ℝ) • (E F - s • F) := by rw [hs]; module

theorem RotorPDE.proof : RotorPDE.Stmt := by
  intro d V _ g N δ t P a hp
  let D := g.deformationOp d δ t
  let B := ∑ i, (N i : ℝ) • rotorBondDeriv d i i
  have hD : D ∈ quadraticPartials d := deformation_mem g δ t
  have hB : B ∈ quadraticPartials d := waveSum_mem N
  have he : (2 : ℝ) • B P = eulerEnd a P - (P.totalDegree : ℝ) • P := by
    simp only [eulerEnd_apply, B, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Nat.cast_mul, Nat.cast_ofNat,
      mul_smul] using hp
  change (D + B) (rotorExpNeg D P) =
    (1 / 2 : ℝ) • (rotorEuler a (rotorExpNeg D P) - (P.totalDegree : ℝ) • rotorExpNeg D P)
  simpa only [expCoeff, rotorExpNeg, eulerEnd_apply, ← LinearMap.add_apply] using
    conjugate_finite (eulerEnd a) D B (quadratic_euler a hD) (quadratic_commute hB hD)
      P P.totalDegree (P.totalDegree : ℝ) he (power_cutoff hD P)

end SigmaModel
