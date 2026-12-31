module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition

/-! # MarkedJet: factorial jets of the local exponent (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jet_const (r : ℕ) (x : E) (v : W) :
    jetNorm r (fun _ : E => v) x = ‖v‖ := by
  unfold jetNorm jetNormOver
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj₀
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) hj₀]
    simp
  · simp

theorem jet_smul (r : ℕ) (x : E) (a : ℝ) (f : E → W) (hf : ContDiff ℝ r f) :
    jetNorm r (fun y => a • f y) x = |a| * jetNorm r f x := by
  unfold jetNorm jetNormOver
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := hf.of_le (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast hjr)
  rw [iteratedFDeriv_const_smul_apply' h.contDiffAt, norm_smul, Real.norm_eq_abs]
  ring

theorem jet_sum {I : Type} (S : Finset I) (r : ℕ) (x : E)
    (f : I → E → W) (hf : ∀ i ∈ S, ContDiff ℝ r (f i)) :
    jetNorm r (fun y => ∑ i ∈ S, f i y) x ≤ ∑ i ∈ S, jetNorm r (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jet_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hf' : ∀ k ∈ S, ContDiff ℝ r (f k) := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    exact (JetNormAdd.proof r (f i) (fun y => ∑ k ∈ S, f k y) x
      (hf i (Finset.mem_insert_self i S)).contDiffAt (ContDiff.sum hf').contDiffAt).trans
      (add_le_add le_rfl (ih hf'))

theorem jet_weighted_sum {I : Type} (S : Finset I) (r : ℕ) (x : E)
    (f : I → E → W) (a : I → ℝ) (B C : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ S, ContDiff ℝ r (f i)) (hb : ∀ i ∈ S, jetNorm r (f i) x ≤ B)
    (ha : ∑ i ∈ S, |a i| ≤ C) :
    jetNorm r (fun y => ∑ i ∈ S, a i • f i y) x ≤ C * B := by
  calc
    _ ≤ ∑ i ∈ S, jetNorm r (fun y => a i • f i y) x :=
      jet_sum S r x _ (fun i hi => (hf i hi).const_smul _)
    _ = ∑ i ∈ S, |a i| * jetNorm r (f i) x :=
      Finset.sum_congr rfl fun i hi => jet_smul r x _ _ (hf i hi)
    _ ≤ ∑ i ∈ S, |a i| * B :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)
    _ = (∑ i ∈ S, |a i|) * B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hB

theorem jet_of_derivative_bound (r : ℕ) (f : E → W) (x : E) (B : ℝ)
    (h : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    jetNorm r f x ≤ (r + 1 : ℝ) * B := by
  unfold jetNorm jetNormOver
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), B := by
      apply Finset.sum_le_sum
      intro j hj
      have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hfac)).trans
        (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = _ := by simp [Nat.cast_add]

theorem jet_sub (r : ℕ) (x : E) (f g : E → W) (hf : ContDiff ℝ r f)
    (hg : ContDiff ℝ r g) :
    jetNorm r (fun y => f y - g y) x ≤ jetNorm r f x + jetNorm r g x := by
  have h := JetNormAdd.proof r f (fun y => (-1 : ℝ) • g y) x
    hf.contDiffAt (hg.const_smul _).contDiffAt
  rw [jet_smul r x (-1) g hg] at h
  simpa [sub_eq_add_neg] using h

theorem jet_bilinear {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (r : ℕ) (x : E)
    (f : E → U) (g : E → V) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    jetNorm r (fun y => L (f y) (g y)) x ≤ jetNorm r f x * jetNorm r g x :=
  (JetNormBilinear.proof L r f g x hf.contDiffAt hg.contDiffAt).trans
    (mul_le_of_le_one_left (mul_nonneg (JetNormNonneg.proof r f x)
      (JetNormNonneg.proof r g x)) hL)

theorem jet_centered (r : ℕ) (x : E) (f : E → W) (hf : ContDiff ℝ r f) :
    jetNorm r (fun y => f y - f x) x ≤ 2 * jetNorm r f x := by
  have h := jet_sub r x f (fun _ => f x) hf contDiff_const
  rw [jet_const] at h
  have hv : ‖f x‖ ≤ jetNorm r f x := by
    unfold jetNorm jetNormOver
    have hs := Finset.single_le_sum
      (s := Finset.range (r + 1))
      (f := fun j => (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j f x‖)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ r))
    simpa using hs
  linarith

/-- A smooth map with jet norm bounded by a power of a common positive budget. -/
structure JetPower (r : ℕ) (x : E) (B : ℝ) (d : ℕ) (f : E → W) : Prop where
  smooth : ContDiff ℝ r f
  bound : jetNorm r f x ≤ B ^ d

namespace JetPower

variable {r : ℕ} {x : E} {B : ℝ} {d e : ℕ}

theorem mono {f : E → W} (h : JetPower r x B d f) (hB : 1 ≤ B) (hd : d ≤ e) :
    JetPower r x B e f :=
  ⟨h.smooth, h.bound.trans (pow_le_pow_right₀ hB hd)⟩

theorem const (v : W) (h : ‖v‖ ≤ B ^ d) : JetPower r x B d (fun _ : E => v) :=
  ⟨contDiff_const, by rwa [jet_const]⟩

theorem add {f g : E → W} (hf : JetPower r x B d f) (hg : JetPower r x B e g)
    (hB : 2 ≤ B) : JetPower r x B (max d e + 1) (fun y => f y + g y) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  have h₁ := (hf.mono (by linarith : 1 ≤ B) (le_max_left d e)).bound
  have h₂ := (hg.mono (by linarith : 1 ≤ B) (le_max_right d e)).bound
  refine (JetNormAdd.proof r f g x hf.smooth.contDiffAt hg.smooth.contDiffAt).trans ?_
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hB (pow_nonneg (by linarith : 0 ≤ B) (max d e))]

theorem sub {f g : E → W} (hf : JetPower r x B d f) (hg : JetPower r x B e g)
    (hB : 2 ≤ B) : JetPower r x B (max d e + 1) (fun y => f y - g y) := by
  refine ⟨hf.smooth.sub hg.smooth, ?_⟩
  have h₁ := (hf.mono (by linarith : 1 ≤ B) (le_max_left d e)).bound
  have h₂ := (hg.mono (by linarith : 1 ≤ B) (le_max_right d e)).bound
  refine (jet_sub r x f g hf.smooth hg.smooth).trans ?_
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hB (pow_nonneg (by linarith : 0 ≤ B) (max d e))]

theorem bilinear {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V →L[ℝ] W) (hL : ‖L‖ ≤ 1) {f : E → U} {g : E → V}
    (hf : JetPower r x B d f) (hg : JetPower r x B e g) (hB : 0 ≤ B) :
    JetPower r x B (d + e) (fun y => L (f y) (g y)) := by
  refine ⟨(L.contDiff.comp hf.smooth).clm_apply hg.smooth, ?_⟩
  rw [pow_add]
  exact (jet_bilinear L hL r x f g hf.smooth hg.smooth).trans
    (mul_le_mul hf.bound hg.bound (JetNormNonneg.proof r g x) (pow_nonneg hB _))

theorem weighted {I : Type} (S : Finset I) (f : I → E → W) (a : I → ℝ)
    (hB : 0 ≤ B) (hf : ∀ i ∈ S, JetPower r x B d (f i)) (ha : ∑ i ∈ S, |a i| ≤ B ^ e) :
    JetPower r x B (e + d) (fun y => ∑ i ∈ S, a i • f i y) := by
  refine ⟨ContDiff.sum fun i hi => (hf i hi).smooth.const_smul _, ?_⟩
  rw [pow_add]
  exact jet_weighted_sum S r x f a _ _ (pow_nonneg hB _) (fun i hi => (hf i hi).smooth)
    (fun i hi => (hf i hi).bound) ha

theorem const_smul (a : ℝ) {f : E → W} (ha : |a| ≤ B ^ e)
    (hf : JetPower r x B d f) (hB : 0 ≤ B) :
    JetPower r x B (e + d) (fun y => a • f y) := by
  refine ⟨hf.smooth.const_smul _, ?_⟩
  rw [jet_smul r x a f hf.smooth, pow_add]
  exact mul_le_mul ha hf.bound (JetNormNonneg.proof r f x) (pow_nonneg hB _)

end JetPower

end SigmaModel.MarkedJets
