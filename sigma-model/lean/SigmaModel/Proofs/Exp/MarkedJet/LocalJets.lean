module

public import SigmaModel.Proofs.Exp.MarkedJet.Smooth
public import SigmaModel.Proofs.Exp.MarkedJet.Kernels
public import SigmaModel.Proofs.Exp.MarkedJet.JetAlgebra
public import SigmaModel.Proofs.Exp.MarkedJet.RotationJets
public import SigmaModel.Proofs.Exp.MarkedJet.CutoffJets

/-! # MarkedJet: local exponent jet bounds (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg ContinuousLinearMap
open scoped Matrix

private theorem finite_abs_sum {I J : Type} [Fintype I] (a : J → ℝ)
    (e : I → J) (he : Function.Injective e) (h : Summable fun j => ‖a j‖)
    {C : ℝ} (hC : ∑' j, ‖a j‖ ≤ C) : ∑ i, |a (e i)| ≤ C := by
  classical
  calc
    _ = ∑ j ∈ (Finset.univ : Finset I).image e, |a j| := by
      rw [Finset.sum_image (fun _ _ _ _ h => he h)]
    _ ≤ _ := by
      simp only [← Real.norm_eq_abs]
      exact (h.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans hC

theorem finite_row_budget {I J K : Type} [Fintype K] {A : I → J → ℝ} {R C : ℝ}
    (h : KernelLe (fun _ _ => 0) 0 A R C) (i : I) (e : K → J)
    (he : Function.Injective e) : ∑ k, |A i (e k)| ≤ R := by
  have hh := h.1 i
  simp only [zero_mul, Real.exp_zero, one_mul] at hh
  exact finite_abs_sum (A i) e he hh.1 hh.2

theorem finite_col_budget {I J K : Type} [Fintype K] {A : I → J → ℝ} {R C : ℝ}
    (h : KernelLe (fun _ _ => 0) 0 A R C) (j : J) (e : K → I)
    (he : Function.Injective e) : ∑ k, |A (e k) j| ≤ C := by
  have hh := h.2 j
  simp only [zero_mul, Real.exp_zero, one_mul] at hh
  exact finite_abs_sum (fun i => A i j) e he hh.1 hh.2

private theorem JP_inner {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℕ} {x : E} {B : ℝ}
    {d e : ℕ} {f g : E → H} (hf : JetPower r x B d f) (hg : JetPower r x B e g)
    (hB : 0 ≤ B) : JetPower r x B (d + e) (fun y => inner ℝ (f y) (g y)) :=
  JetPower.bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hf hg hB

private theorem JP_smul {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ} {x : E} {B : ℝ}
    {d e : ℕ} {f : E → ℝ} {g : E → H} (hf : JetPower r x B d f)
    (hg : JetPower r x B e g) (hB : 0 ≤ B) :
    JetPower r x B (d + e) (fun y => f y • g y) :=
  JetPower.bilinear (lsmul ℝ ℝ) opNorm_lsmul_le hf hg hB

private theorem JP_normSq {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℕ} {x : E} {B : ℝ}
    {d : ℕ} {f : E → H} (hf : JetPower r x B d f) (hB : 0 ≤ B) :
    JetPower r x B (d + d) (fun y => ‖f y‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using JP_inner hf hf hB

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m : ℕ} (X : StepOn 𝕜 n G G') (A : Fin m → G' → Skew n) (V : Config G' n)
  (B : ℝ)

private abbrev JP (d : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : (Fin m → ℝ) → W) : Prop := JetPower 8 0 B d f

section Energy

variable (s : Finset G') (q : Config G n) (d : G' → Amb n)
  (hB : 2 ≤ B)
  (hV : ∀ y : G', JetPower 8 (0 : Fin m → ℝ) B 1
    (fun z : Fin m → ℝ => (rotateSpins A z V y : Amb n)))
  (hc₀ : |√X.S.c₀| ≤ B)

private noncomputable def EData (z : Fin m → ℝ) :=
  X.energyIn s false q (rotateSpins A z V) d

include hB hV hc₀ in
private theorem output_root_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (j : Fin 2 × X.T'.bondsIn s) :
    JP B 3 (fun z => (EData X A V s q d z).X' j) := by
  have hgrad (f : X.T'.bondsIn s) :
      JP B 2 (fun z => X.T'.diff (rotateSpins A z V) f) :=
    (hV (X.T'.tip f)).sub (hV f.1.1) hB
  classical
  change JP B 3 (fun z => if j.1 = 0 then
    √X.S.c₀ • X.T'.diff (rotateSpins A z V) j.2
    else ∑ f : X.T'.bondsIn s, X.ker.root' j.2 f • X.T'.diff (rotateSpins A z V) f)
  by_cases hj : j.1 = 0
  · simp only [hj, ite_true]
    exact JetPower.const_smul (e := 1) _ (by simpa using hc₀) (hgrad _) (by linarith)
  · simp only [hj, ite_false]
    exact JetPower.weighted Finset.univ _ _ (by linarith) (fun f _ => hgrad f)
      (by simpa using hroot j.2)

include hB hV hc₀ in
private theorem output_zeta_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (j : Fin 2 × X.T'.bondsIn s) :
    JP B 3 (fun z => (EData X A V s q d z).ζ j) := by
  classical
  unfold EData EnergyData.ζ EnergyData.Long
  simp only [StepOn.energyIn, Bool.false_eq_true, false_and, ite_false]
  by_cases hj : j.1 = 0
  · simp only [hj, ite_true]
    have hgrad : JP B 2 (fun z => X.T'.diff (rotateSpins A z V) j.2) :=
      (hV (X.T'.tip j.2)).sub (hV j.2.1.1) hB
    exact JetPower.const_smul (e := 1) (√X.S.c₀) (by simpa using hc₀)
      hgrad (by linarith)
  · simp only [hj, ite_false, one_smul]
    exact output_root_power X A V B s q d hB hV hc₀ hroot j

include hB hV hc₀ in
private theorem carry_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (h : (Fin 2 × X.edges s) ⊕ s) :
    JP B 4 (fun z => (EData X A V s q d z).zw h) := by
  change JP B 4 (fun z => ∑ j : Fin 2 × X.T'.bondsIn s,
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2) •
      (EData X A V s q d z).ζ j)
  exact JetPower.weighted Finset.univ _ _ (by linarith)
    (fun j _ => output_zeta_power X A V B s q d hB hV hc₀ hroot j)
    (by simpa using hM h)

include hB hV hc₀ in
private theorem normal_carry_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hN : ∀ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s) :
    JP B 4 (fun z => (EData X A V s q d z).Nζ h) := by
  change JP B 4 (fun z => ∑ j : Fin 2 × X.T'.bondsIn s,
    X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2) •
      (EData X A V s q d z).ζ j)
  exact JetPower.weighted Finset.univ _ _ (by linarith)
    (fun j _ => output_zeta_power X A V B s q d hB hV hc₀ hroot j)
    (by simpa using hN h)

private theorem JP_half {d' : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : JP B d' f)
    (hB' : 0 ≤ B) : JP B d' (fun z => f z / 2) := by
  have h := JetPower.const_smul (e := 0) (1 / 2 : ℝ) (by norm_num) hf hB'
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

include hB hV hc₀ in
private theorem block_energy_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (hd : ∀ Y, ‖d Y‖ ≤ B) (Y : s) :
    JP B 10 (fun z => (EData X A V s q d z).B Y) := by
  have hobs : JP B 2 (fun z => (rotateSpins A z V Y : Amb n) - d Y) :=
    (hV Y).sub (JetPower.const (d := 1) (d Y) (by simpa using hd Y)) hB
  have hcarry := carry_power X A V B s q d hB hV hc₀ hroot hM (.inr Y)
  change JP B 10 (fun z =>
    ‖(rotateSpins A z V Y : Amb n) - d Y - (EData X A V s q d z).zw (.inr Y)‖ ^ 2 / 2)
  exact JP_half B (JP_normSq (hobs.sub hcarry hB) (by linarith)) (by linarith)

include hB hV hc₀ in
private theorem normal_energy_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hN : ∀ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s) :
    JP B 8 (fun z => (EData X A V s q d z).N h) := by
  change JP B 8 (fun z => ‖(EData X A V s q d z).Nζ h‖ ^ 2 / 2)
  exact JP_half B (JP_normSq (normal_carry_power X A V B s q d hB hV hc₀ hroot hN h)
    (by linarith)) (by linarith)

private theorem fine_X_value (z : Fin m → ℝ) (j : Fin 2 × X.edges s) :
    (EData X A V s q d z).X j =
      if j.1 = 0 then √X.S.c₀ • X.T.diff q j.2 else
        ∑ f : X.edges s, X.ker.root j.2 f • X.T.diff q f := rfl

include hB hc₀ in
private theorem fine_root_power
    (hroot : ∀ f : X.edges s, ∑ k : X.edges s, |X.ker.root f k| ≤ B)
    (j : Fin 2 × X.edges s) : JP B 2 (fun z => (EData X A V s q d z).X j) := by
  have hgrad (f : X.edges s) : ‖X.T.diff q f‖ ≤ B := by
    unfold Periods.diff
    refine (norm_sub_le _ _).trans ?_
    simp
    linarith
  have hcard : ‖if j.1 = 0 then √X.S.c₀ • X.T.diff q j.2 else
      ∑ f : X.edges s, X.ker.root j.2 f • X.T.diff q f‖ ≤ B ^ 2 := by
    by_cases hj : j.1 = 0
    · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs, pow_two]
      exact mul_le_mul hc₀ (hgrad _) (norm_nonneg _) (by linarith)
    · rw [ite_eq_right hj, pow_two]
      calc
        _ ≤ ∑ f : X.edges s, ‖X.ker.root j.2 f • X.T.diff q f‖ := norm_sum_le _ _
        _ ≤ ∑ f : X.edges s, |X.ker.root j.2 f| * B := by
          apply Finset.sum_le_sum
          intro f hf
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hgrad f) (abs_nonneg _)
        _ = (∑ f : X.edges s, |X.ker.root j.2 f|) * B := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hroot _) (by linarith)
  exact JetPower.const _ hcard

private theorem JP_two_sum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} (f : Fin 2 → (Fin m → ℝ) → W) (h : ∀ i, JP B k (f i)) (hB' : 2 ≤ B) :
    JP B (1 + k) (fun z => ∑ i, f i z) := by
  have hs := JetPower.weighted (e := 1) Finset.univ f (fun _ => (1 : ℝ)) (by linarith)
    (fun i _ => h i) (by simpa using hB')
  simpa using hs

include hB hV in
private theorem obs_power (hd : ∀ Y, ‖d Y‖ ≤ B) (Y : s) :
    JP B 2 (fun z => (EData X A V s q d z).obs Y) :=
  (hV Y).sub (JetPower.const (d := 1) (d Y) (by simpa using hd Y)) hB

include hB hV hc₀ in
private theorem U_energy_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hrootFine : ∀ f : X.edges s, ∑ k : X.edges s, |X.ker.root f k| ≤ B)
    (hMfine : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ ρ : Fin 2 × X.edges s,
      |X.ker.isoM (.inl (ρ.1, ρ.2)) (j.1, j.2)| ≤ B)
    (hMblock : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ Y : s,
      |X.ker.isoM (.inr Y) (j.1, j.2)| ≤ B)
    (hd : ∀ Y, ‖d Y‖ ≤ B) (f : X.T'.bondsIn s) :
    JP B 9 (fun z => (EData X A V s q d z).U f) := by
  let D := EData X A V s q d
  change JP B 9 (fun z => ∑ i, inner ℝ ((D z).ζ (i, f))
    ((∑ ρ : Fin 2 × X.edges s, X.ker.isoM (.inl (ρ.1, ρ.2)) (i, f) • (D z).X ρ) +
      (∑ Y : s, X.ker.isoM (.inr Y) (i, f) • (D z).obs Y) - (D z).X' (i, f)))
  apply JP_two_sum B (k := 8) _ _ hB
  intro i
  have h₁ : JP B 3 (fun z => ∑ ρ : Fin 2 × X.edges s,
      X.ker.isoM (.inl (ρ.1, ρ.2)) (i, f) • (D z).X ρ) :=
    JetPower.weighted Finset.univ _ _ (by linarith)
      (fun ρ _ => fine_root_power X A V B s q d hB hc₀ hrootFine ρ) (by simpa using hMfine (i, f))
  have h₂ : JP B 3 (fun z => ∑ Y : s,
      X.ker.isoM (.inr Y) (i, f) • (D z).obs Y) :=
    JetPower.weighted Finset.univ _ _ (by linarith)
      (fun Y _ => obs_power X A V B s q d hB hV hd Y) (by simpa using hMblock (i, f))
  exact JP_inner (output_zeta_power X A V B s q d hB hV hc₀ hroot (i, f))
    ((h₁.add h₂ hB).sub (output_root_power X A V B s q d hB hV hc₀ hroot (i, f)) hB)
    (by linarith)

include hB hV hc₀ in
private theorem Z_energy_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (hN : ∀ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (hMcol : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ h : (Fin 2 × X.edges s) ⊕ s,
      |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (hNcol : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (f : X.T'.bondsIn s) :
    JP B 11 (fun z => (EData X A V s q d z).Z f) := by
  let D := EData X A V s q d
  change JP B 11 (fun z => (∑ i, inner ℝ ((D z).ζ (i, f)) ((D z).ζ (i, f) -
    (∑ ρ : (Fin 2 × X.edges s) ⊕ s,
      X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (i, f) • (D z).zw ρ) -
    (∑ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (i, f) • (D z).Nζ h))) / 2)
  apply JP_half B _ (by linarith)
  apply JP_two_sum B (k := 10) _ _ hB
  intro i
  have h₁ : JP B 5 (fun z => ∑ ρ : (Fin 2 × X.edges s) ⊕ s,
      X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (i, f) • (D z).zw ρ) :=
    JetPower.weighted Finset.univ _ _ (by linarith)
      (fun ρ _ => carry_power X A V B s q d hB hV hc₀ hroot hM ρ)
      (by simpa using hMcol (i, f))
  have h₂ : JP B 5 (fun z => ∑ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (i, f) • (D z).Nζ h) :=
    JetPower.weighted Finset.univ _ _ (by linarith)
      (fun h _ => normal_carry_power X A V B s q d hB hV hc₀ hroot hN h)
      (by simpa using hNcol (i, f))
  have hz := output_zeta_power X A V B s q d hB hV hc₀ hroot (i, f)
  exact JP_inner hz ((hz.sub h₁ hB).sub h₂ hB) (by linarith)

include hB hc₀ in
private theorem fine_constant_power
    (hrootFine : ∀ f : X.edges s, ∑ k : X.edges s, |X.ker.root f k| ≤ B)
    (hc : |X.S.c₀| ≤ B) (hds : |X.S.dStar| ≤ B) (hu : |X.u| ≤ B)
    (e : X.edges s) : JP B 5 (fun _ : Fin m → ℝ =>
      surrogate X.S.c₀ X.S.dStar X.u ‖X.T.diff q e‖ +
        X.T.mask X.S.rStar X.u q e * (‖(EData X A V s q d 0).X (1, e)‖ ^ 2 / 2)) := by
  let D := EData X A V s q d
  have hgrad : ‖X.T.diff q e‖ ≤ B := by
    unfold Periods.diff
    refine (norm_sub_le _ _).trans ?_
    simp
    linarith
  have hB₀ : 0 ≤ B := by linarith
  have hs : |surrogate X.S.c₀ X.S.dStar X.u ‖X.T.diff q e‖| ≤ B ^ 3 := by
    unfold surrogate
    split
    · rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _),
        abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      have h := mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)
        (by positivity) hB₀
      calc
        _ ≤ (B * B ^ 2) / 2 := div_le_div_of_nonneg_right h (by norm_num)
        _ ≤ B ^ 3 := by
          rw [← pow_succ']
          exact div_le_self (pow_nonneg hB₀ 3) (by norm_num)
    · rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul hds hu (abs_nonneg _) hB₀) hgrad (norm_nonneg _) (by positivity)
  have hm : |X.T.mask X.S.rStar X.u q e| ≤ 1 := by
    unfold Periods.mask
    split_ifs <;> norm_num
  have hx : ‖(D 0).X (1, e)‖ ≤ B ^ 2 := by
    have h := (fine_root_power X A V B s q d hB hc₀ hrootFine (1, e)).bound
    dsimp only [D]
    simp only [fine_X_value, jet_const] at h ⊢
    exact h
  apply JetPower.const
  rw [Real.norm_eq_abs]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (norm_nonneg _),
    abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have h : |X.T.mask X.S.rStar X.u q e| * (‖(D 0).X (1, e)‖ ^ 2 / 2) ≤ B ^ 4 := by
    calc
      _ ≤ 1 * ((B ^ 2) ^ 2 / 2) := by gcongr
      _ ≤ _ := by rw [one_mul, ← pow_mul]; exact div_le_self (pow_nonneg hB₀ _) (by norm_num)
  have he : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hB (pow_nonneg hB₀ 4)]

include hB hV hc₀ in
private theorem fine_energy_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hrootFine : ∀ f : X.edges s, ∑ k : X.edges s, |X.ker.root f k| ≤ B)
    (hM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (hc : |X.S.c₀| ≤ B) (hds : |X.S.dStar| ≤ B) (hu : |X.u| ≤ B)
    (e : X.edges s) : JP B 10 (fun z => (EData X A V s q d z).F e) := by
  let D := EData X A V s q d
  have hB₀ : 0 ≤ B := by linarith
  have hconst := fine_constant_power X A V B s q d hB hc₀ hrootFine hc hds hu e
  have hcross : JP B 7 (fun z => ∑ i, inner ℝ ((D z).zw (.inl (i, e))) ((D z).X (i, e))) :=
    JP_two_sum B _ (fun i =>
      JP_inner (carry_power X A V B s q d hB hV hc₀ hroot hM (.inl (i, e)))
        (fine_root_power X A V B s q d hB hc₀ hrootFine (i, e)) hB₀) hB
  have hsq : JP B 9 (fun z => ∑ i, ‖(D z).zw (.inl (i, e))‖ ^ 2) :=
    JP_two_sum B _ (fun i =>
      JP_normSq (carry_power X A V B s q d hB hV hc₀ hroot hM (.inl (i, e))) hB₀) hB
  change JP B 10 (fun z =>
    surrogate X.S.c₀ X.S.dStar X.u ‖X.T.diff q e‖ +
      X.T.mask X.S.rStar X.u q e * (‖(D z).X (1, e)‖ ^ 2 / 2) -
      (∑ i, inner ℝ ((D z).zw (.inl (i, e))) ((D z).X (i, e))) +
      (∑ i, ‖(D z).zw (.inl (i, e))‖ ^ 2) / 2)
  dsimp only [D] at hcross hsq ⊢
  simp only [fine_X_value] at hconst hcross ⊢
  exact (hconst.sub hcross hB).add (JP_half B hsq hB₀) hB

include hB hV hc₀ in
theorem energy_carry_power
    (hroot : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B)
    (hM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
      ∑ j : Fin 2 × X.T'.bondsIn s,
        |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B)
    (h : (Fin 2 × X.edges s) ⊕ s) :
    JetPower 8 (0 : Fin m → ℝ) B 4
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).zw h) :=
  carry_power X A V B s q d hB hV hc₀ hroot hM h

end Energy

/-- Absolute budgets for the coefficients inspected by a regional energy. -/
structure RegionalKernelBudget (s : Finset G') (B : ℝ) : Prop where
  root : ∀ f : X.T'.bondsIn s, ∑ k : X.T'.bondsIn s, |X.ker.root' f k| ≤ B
  rootFine : ∀ f : X.edges s, ∑ k : X.edges s, |X.ker.root f k| ≤ B
  isoM : ∀ h : (Fin 2 × X.edges s) ⊕ s,
    ∑ j : Fin 2 × X.T'.bondsIn s,
      |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B
  isoN : ∀ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
    ∑ j : Fin 2 × X.T'.bondsIn s,
      |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B
  isoMfineCol : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ ρ : Fin 2 × X.edges s,
    |X.ker.isoM (.inl (ρ.1, ρ.2)) (j.1, j.2)| ≤ B
  isoMblockCol : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ Y : s,
    |X.ker.isoM (.inr Y) (j.1, j.2)| ≤ B
  isoMCol : ∀ j : Fin 2 × X.T'.bondsIn s, ∑ h : (Fin 2 × X.edges s) ⊕ s,
    |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B
  isoNCol : ∀ j : Fin 2 × X.T'.bondsIn s,
    ∑ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (j.1, j.2)| ≤ B

theorem regional_energy_power (s : Finset G') (q : Config G n) (d : G' → Amb n)
    (hB : 2 ≤ B) (hV : ∀ y : G', JetPower 8 (0 : Fin m → ℝ) B 1
      (fun z : Fin m → ℝ => (rotateSpins A z V y : Amb n)))
    (hc₀ : |√X.S.c₀| ≤ B) (hc : |X.S.c₀| ≤ B) (hds : |X.S.dStar| ≤ B)
    (hu : |X.u| ≤ B) (hd : ∀ Y, ‖d Y‖ ≤ B) (hk : RegionalKernelBudget X s B) :
    (∀ e : X.edges s, JetPower 8 (0 : Fin m → ℝ) B 11
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).F e)) ∧
    (∀ Y : s, JetPower 8 (0 : Fin m → ℝ) B 11
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).B Y)) ∧
    (∀ f : X.T'.bondsIn s, JetPower 8 (0 : Fin m → ℝ) B 11
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).U f)) ∧
    (∀ f : X.T'.bondsIn s, JetPower 8 (0 : Fin m → ℝ) B 11
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).Z f)) ∧
    (∀ h : (Fin 2 × X.T'.bondsIn s) ⊕ X.T'.plaquettesIn s,
      JetPower 8 (0 : Fin m → ℝ) B 11
      (fun z => (X.energyIn s false q (rotateSpins A z V) d).N h)) := by
  have hB₁ : 1 ≤ B := by linarith
  exact ⟨fun e => (fine_energy_power X A V B s q d hB hV hc₀ hk.root hk.rootFine hk.isoM
      hc hds hu e).mono hB₁ (by decide),
    fun Y => (block_energy_power X A V B s q d hB hV hc₀ hk.root hk.isoM hd Y).mono hB₁ (by decide),
    fun f => (U_energy_power X A V B s q d hB hV hc₀ hk.root hk.rootFine
      hk.isoMfineCol hk.isoMblockCol hd f).mono hB₁ (by decide),
    fun f => Z_energy_power X A V B s q d hB hV hc₀ hk.root hk.isoM hk.isoN hk.isoMCol hk.isoNCol f,
    fun h => (normal_energy_power X A V B s q d hB hV hc₀ hk.root hk.isoN h).mono hB₁ (by decide)⟩

