module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.Jets.Chart

/-!
# Rotation jets for CentreRows (L1336, L1361)
-/

public section

namespace SigmaModel.ExpCentreRows

open ContinuousLinearMap ObsJets
open scoped Topology

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bounds in operator norm on a rotation pullback at the origin. -/
def BoundedJet (f : E → F) (a : ℝ) : Prop :=
  ContDiffAt ℝ (⊤ : ℕ∞) f 0 ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f 0‖ ≤ a

theorem BoundedJet.mk_of_bounds {f : E → F} {a : ℝ}
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) f 0)
    (hb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f 0‖ ≤ a) : BoundedJet f a := ⟨hs, hb⟩

theorem BoundedJet.mono {f : E → F} {a b : ℝ} (hf : BoundedJet f a)
    (hab : a ≤ b) : BoundedJet f b :=
  ⟨hf.1, fun j hj => (hf.2 j hj).trans hab⟩

theorem BoundedJet.const (c : F) : BoundedJet (fun _ : E => c) ‖c‖ := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const]

theorem BoundedJet.add {f g : E → F} {a b : ℝ} (hf : BoundedJet f a)
    (hg : BoundedJet g b) : BoundedJet (fun z => f z + g z) (a + b) := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  rw [show (fun z => f z + g z) = f + g by rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

theorem BoundedJet.smul {f : E → F} {a : ℝ} (hf : BoundedJet f a) (c : ℝ) :
    BoundedJet (fun z => c • f z) (|c| * a) := by
  refine ⟨hf.1.const_smul c, fun j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hf.1.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj) (abs_nonneg _)

theorem BoundedJet.sub {f g : E → F} {a b : ℝ} (hf : BoundedJet f a)
    (hg : BoundedJet g b) : BoundedJet (fun z => f z - g z) (a + b) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem BoundedJet.sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {a : ι → ℝ}
    (hf : ∀ i ∈ s, BoundedJet (f i) (a i)) :
    BoundedJet (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BoundedJet.const (E := E) (0 : F))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem BoundedJet.bilinear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : F →L[ℝ] H →L[ℝ] W) {f : E → F} {g : E → H} {a b : ℝ}
    (hf : BoundedJet f a) (hg : BoundedJet g b) :
    BoundedJet (fun z => L (f z) (g z)) (‖L‖ * 256 * a * b) := by
  refine ⟨(L.contDiff.contDiffAt.comp 0 hf.1).clm_apply hg.1, fun j hj => ?_⟩
  have ha := (norm_nonneg _).trans (hf.2 0 (by omega))
  have hb := (norm_nonneg _).trans (hg.2 0 (by omega))
  obtain ⟨s, hs, hd⟩ := hf.1.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨t, ht, hd'⟩ := hg.1.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨v, hv, hvo, hv₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hs ht)
  rw [← iteratedFDerivWithin_of_isOpen j hvo hv₀]
  apply (L.norm_iteratedFDerivWithin_le_of_bilinear
    (hd.mono fun z hz => (hv hz).1) (hd'.mono fun z hz => (hv hz).2)
    hvo.uniqueDiffOn hv₀ le_rfl).trans
  simp only [iteratedFDerivWithin_of_isOpen _ hvo hv₀]
  calc
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a * b) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg L)
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.2 i (hi'.trans hj)) (hg.2 (j - i) ((Nat.sub_le _ _).trans hj))
          (norm_nonneg _) ha) (by positivity)
    _ = ‖L‖ * 2 ^ j * a * b := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
      ring
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans (by norm_num)

theorem BoundedJet.weighted {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    {f : ι → E → F} {a B : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, c i ≠ 0 → BoundedJet (f i) a)
    (hB : ∑ i ∈ S, |c i| ≤ B) :
    BoundedJet (fun z => ∑ i ∈ S, c i • f i z) (B * a) := by
  have hterm (i : ι) (hi : i ∈ S) :
      BoundedJet (fun z => c i • f i z) (|c i| * a) := by
    by_cases hc : c i = 0
    · simpa [hc] using (BoundedJet.const (E := E) (0 : F))
    · exact (h i hi hc).smul _
  apply (BoundedJet.sum S hterm).mono
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hB ha

theorem BoundedJet.nonneg {f : E → F} {a : ℝ} (h : BoundedJet f a) : 0 ≤ a :=
  (norm_nonneg _).trans (h.2 0 (by omega))

theorem BoundedJet.smulFun {f : E → ℝ} {g : E → F} {a b : ℝ}
    (hf : BoundedJet f a) (hg : BoundedJet g b) :
    BoundedJet (fun z => f z • g z) (256 * a * b) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply (hf.bilinear (lsmul ℝ ℝ) hg).mono
  have h := norm_smul_bilinear (W := F)
  calc
    _ ≤ 1 * 256 * a * b := by gcongr
    _ = _ := by ring

theorem BoundedJet.inner {n : ℕ} {f g : E → Amb n} {a b : ℝ}
    (hf : BoundedJet f a) (hg : BoundedJet g b) :
    BoundedJet (fun z => inner ℝ (f z) (g z)) (256 * a * b) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply (hf.bilinear (innerSL ℝ) hg).mono
  have h : ‖innerSL ℝ (E := Amb n)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    simp
  calc
    _ ≤ 1 * 256 * a * b := by gcongr
    _ = _ := by ring

theorem BoundedJet.tang {n : ℕ} {f g : E → Amb n} {a b : ℝ}
    (hf : BoundedJet f a) (hg : BoundedJet g b) :
    BoundedJet (fun z => tang (f z) (g z)) ((1 + 65536 * a ^ 2) * b) := by
  have h := hg.sub ((hf.inner hg).smulFun hf)
  unfold SigmaModel.tang
  apply h.mono
  ring_nf
  rfl

theorem BoundedJet.toJetAt {ι : Type} {n : ℕ} {f : Config ι n → F} {V : Config ι n}
    {u a : ℝ} (hs : ∀ m (A : Fin m → ι → Skew n),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => f (rotateSpins A z V)) 0)
    (hb : ∀ m ≤ 8, ∀ A : Fin m → ι → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      BoundedJet (fun z => f (rotateSpins A z V)) a) : JetAt 8 u f V a := by
  refine ⟨fun m A => (hs m A).of_le (by simp), fun m hm A hA => ?_⟩
  have h := (hb m hm A hA).2 m hm
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h
  simp [Pi.norm_single]

section Residual

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
  (D : J → I → ℝ) (C : I → I → ℝ)
  (p : I → E → Amb n) (f : J → E → Amb n)

/-- A finite residual row reads the affine jets only along the nonzero covariance links. -/
theorem residualBound (r : J) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : ∀ x, BoundedJet (p x) 2)
    (hrow : ∑ x, |D r x| ≤ b)
    (hcol : ∀ y, ∑ h, |D h y| ≤ b)
    (hcov : ∀ x, ∑ y, |C x y| ≤ c)
    (hf : BoundedJet (f r) a)
    (hlocal : ∀ x y h, D r x ≠ 0 → C x y ≠ 0 → D h y ≠ 0 → BoundedJet (f h) a) :
    BoundedJet (fun z => ∑ x, D r x •
      (-tang (p x z) (∑ y, C x y • tang (p y z) (∑ h, D h y • f h z))) + f r z)
      ((b * (262145 ^ 2 * c * b) + 1) * a) := by
  classical
  have ht (x : I) (hx : D r x ≠ 0) (y : I) (hy : C x y ≠ 0) :
      BoundedJet (fun z => ∑ h, D h y • f h z) (b * a) :=
    BoundedJet.weighted Finset.univ (fun h => D h y) ha
      (fun h _ hh => hlocal x y h hx hy hh) (hcol y)
  have hv (x : I) (hx : D r x ≠ 0) : BoundedJet
      (fun z => ∑ y, C x y • tang (p y z) (∑ h, D h y • f h z))
      (c * (262145 * (b * a))) := by
    apply BoundedJet.weighted Finset.univ _ (by positivity)
    · intro y _ hy
      exact ((hp y).tang (ht x hx y hy)).mono (by ring_nf; exact le_rfl)
    · exact hcov x
  have hm (x : I) (hx : D r x ≠ 0) :
      BoundedJet (fun z => -tang (p x z)
        (∑ y, C x y • tang (p y z) (∑ h, D h y • f h z))) (262145 ^ 2 * c * b * a) := by
    have h := ((hp x).tang (hv x hx)).smul (-1)
    simpa using h.mono (show |(-1 : ℝ)| *
      ((1 + 65536 * 2 ^ 2) * (c * (262145 * (b * a)))) ≤ _ by
      rw [abs_neg, abs_one]; ring_nf; exact le_rfl)
  have hr := BoundedJet.weighted Finset.univ (D r) (by positivity :
    0 ≤ 262145 ^ 2 * c * b * a) (fun x _ hx => hm x hx) hrow
  exact (hr.add hf).mono (by ring_nf; exact le_rfl)

end Residual

end SigmaModel.ExpCentreRows

