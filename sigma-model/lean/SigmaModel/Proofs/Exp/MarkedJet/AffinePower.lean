module

public import SigmaModel.Proofs.Exp.MarkedJet.LocalJets
public import SigmaModel.Proofs.Exp.MarkedJet.CutoffPower

/-! # MarkedJet: bounds on the affine and stationary squares (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : Fin m → G' → Skew n) (V : Config G' n) (B : ℝ)

private abbrev JP (d : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : (Fin m → ℝ) → W) : Prop := JetPower 8 0 B d f

/-- Absolute budgets for the kernels of the affine field. -/
structure AffineBudget : Prop where
  rowFree : ∀ h, ∑ x ∈ X.free s.B s.m, |X.rowK h x| ≤ B
  rowFixed : ∀ h, ∑ x ∈ X.fixed s.B s.m, |X.rowK h x| ≤ B
  col : ∀ x, ∑ h : X.rows s.B s.m, |X.rowK h x| ≤ B
  cov : ∀ x, ∑ y : X.free s.B s.m, |X.covK s.B s.m x y| ≤ B

private theorem JP_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d e : ℕ} {f g : (Fin m → ℝ) → H} (hf : JP B d f) (hg : JP B e g) (hB : 0 ≤ B) :
    JP B (d + e) (fun y => inner ℝ (f y) (g y)) :=
  JetPower.bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hf hg hB

private theorem JP_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d e : ℕ} {f : (Fin m → ℝ) → ℝ} {g : (Fin m → ℝ) → H} (hf : JP B d f)
    (hg : JP B e g) (hB : 0 ≤ B) : JP B (d + e) (fun y => f y • g y) :=
  JetPower.bilinear (lsmul ℝ ℝ) opNorm_lsmul_le hf hg hB

private theorem JP_tang {d : ℕ} {f g : (Fin m → ℝ) → Amb n} (hf : JP B 1 f)
    (hg : JP B d g) (hB : 2 ≤ B) : JP B (d + 3) (fun y => tang (f y) (g y)) := by
  have hB₀ : 0 ≤ B := by linarith
  have hB₁ : 1 ≤ B := by linarith
  have h := hg.sub (JP_smul B (JP_inner B hf hg hB₀) hf hB₀) hB
  exact h.mono hB₁ (by omega)

variable (hB : 2 ≤ B) (hV : ∀ y : G', JetPower 8 (0 : Fin m → ℝ) B 1
  (fun z : Fin m → ℝ => (rotateSpins A z V y : Amb n)))

include hB hV in
theorem coord_power (x : G) :
    JetPower 8 (0 : Fin m → ℝ) B 4 (fun z => X.coord (rotateSpins A z V) s.q x) := by
  have hT : JP B 1 (fun z => (X.parent (rotateSpins A z V) x : Amb n)) :=
    hV (X.T.blockOf X.g X.T' x)
  have hq : JP B 1 (fun _ : Fin m → ℝ => (s.q x : Amb n)) :=
    JetPower.const _ (by simpa using (show 1 ≤ B by linarith))
  exact JP_tang B hT hq hB

include hB hV in
theorem turn_power (x : G) :
    JetPower 8 (0 : Fin m → ℝ) B 4 (fun z => X.turnSq (rotateSpins A z V) s.q x) := by
  have hT : JP B 1 (fun z => (X.parent (rotateSpins A z V) x : Amb n)) :=
    hV (X.T.blockOf X.g X.T' x)
  have hq : JP B 1 (fun _ : Fin m → ℝ => (s.q x : Amb n)) :=
    JetPower.const _ (by simpa using (show 1 ≤ B by linarith))
  have h := hq.sub hT hB
  change JP B 4 (fun z => ‖(s.q x : Amb n) - X.parent (rotateSpins A z V) x‖ ^ 2)
  have hh := (JP_inner B h h (by linarith)).mono (show 1 ≤ B by linarith)
    (e := 4) (by decide)
  simpa only [real_inner_self_eq_norm_sq] using hh

include hB hV in
theorem cutA_power (hcut : ∀ (f : (Fin m → ℝ) → ℝ) (a b : ℝ),
      a < b → (b - a)⁻¹ ≤ B ^ 2 → JetPower 8 (0 : Fin m → ℝ) B 4 f →
      JetPower 8 (0 : Fin m → ℝ) B 74 (fun y => Bg.descendingCutoff a b (f y)))
    (hu : 0 < X.u) (hK : 1 ≤ X.Kc) (hBu : X.u⁻¹ ≤ B) (x : G) :
    JetPower 8 (0 : Fin m → ℝ) B 74 (fun z => X.cutA (X.turnSq (rotateSpins A z V) s.q x)) := by
  have hA : 0 < X.Kc * X.u := mul_pos (by linarith) hu
  apply hcut
  · nlinarith [sq_pos_of_pos hA]
  · have hwidth : X.u ^ 2 ≤ (2 * X.Kc * X.u) ^ 2 - (X.Kc * X.u) ^ 2 := by
      have hku : X.u ≤ X.Kc * X.u := by simpa using mul_le_mul_of_nonneg_right hK hu.le
      have hsq := pow_le_pow_left₀ hu.le hku 2
      nlinarith
    exact (inv_anti₀ (sq_pos_of_pos hu) hwidth).trans
      (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hBu 2)
  · exact turn_power X s A V B hB hV x

include hB hV in
private theorem phys_parent_power {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (hc₀ : |√X.S.c₀| ≤ B)
    (hk : RegionalKernelBudget X s.B B) (h : RowOf G ⊕ G') :
    JP B 5 (fun z => X.phys s.B (X.parent (rotateSpins A z V)) (rotateSpins A z V) h) := by
  classical
  let D := fun z : Fin m → ℝ => X.quad s.B (X.parent (rotateSpins A z V)) (rotateSpins A z V)
  have hcarry (h : (Fin 2 × X.edges s.B) ⊕ s.B) :
      JP B 4 (fun z => (D z).zw h) := by
    have hh := energy_carry_power X A V B s.B s.q (X.chosen (fun _ => none) s.q)
      hB hV hc₀ hk.root hk.isoM h
    have heq : (fun z => (D z).zw h) =
        (fun z => (X.energyIn s.B false s.q (rotateSpins A z V)
          (X.chosen (fun _ => none) s.q)).zw h) := by
      funext z
      simp only [D, StepOn.quad, EnergyData.zw, EnergyData.ζ, EnergyData.Long,
        EnergyData.X', StepOn.energyIn, Bool.false_eq_true, false_and, ite_false, one_smul]
    rw [heq]
    exact hh
  have hp (x : G) : JP B 1 (fun z => (X.parent (rotateSpins A z V) x : Amb n)) :=
    hV (X.T.blockOf X.g X.T' x)
  have hgrad (e : X.edges s.B) :
      JP B 2 (fun z => X.T.diff (X.parent (rotateSpins A z V)) e) :=
    (hp (X.T.tip e)).sub (hp e.1.1) hB
  have hX (j : Fin 2 × X.edges s.B) : JP B 3 (fun z => (D z).X j) := by
    change JP B 3 (fun z => if j.1 = 0 then
      √X.S.c₀ • X.T.diff (X.parent (rotateSpins A z V)) j.2
      else ∑ f : X.edges s.B, X.ker.root j.2 f • X.T.diff (X.parent (rotateSpins A z V)) f)
    by_cases hj : j.1 = 0
    · simp only [hj, ite_true]
      exact JetPower.const_smul (e := 1) _ (by simpa using hc₀) (hgrad _) (by linarith)
    · simp only [hj, ite_false]
      exact JetPower.weighted Finset.univ _ _ (by linarith) (fun f _ => hgrad f)
        (by simpa using hk.rootFine j.2)
  cases h with
  | inl ρ =>
    obtain ⟨i, e⟩ := ρ
    by_cases he : e ∈ X.edges s.B
    · simp only [StepOn.phys, dite_eq_left he]
      exact (hX (i, ⟨e, he⟩)).sub (hcarry (.inl (i, ⟨e, he⟩))) hB
    · simp only [StepOn.phys, dite_eq_right he]
      exact JetPower.const _ (by simp; positivity)
  | inr Y =>
    by_cases hY : Y ∈ s.B
    · simp only [StepOn.phys, dite_eq_left hY]
      have hobs : JP B 1 (fun z => (D z).obs ⟨Y, hY⟩) := by
        change JP B 1 (fun z => (rotateSpins A z V Y : Amb n) -
          X.chosen (fun _ => none) (X.parent (rotateSpins A z V)) Y)
        simp only [chosen_parent X _ hg hT, sub_self]
        exact JetPower.const _ (by simpa using (show 0 ≤ B by linarith))
      exact hobs.sub (hcarry (.inr ⟨Y, hY⟩)) hB
    · simp only [StepOn.phys, dite_eq_right hY]
      exact JetPower.const _ (by simp; positivity)

include hB hV in
theorem affine_power {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (hc₀ : |√X.S.c₀| ≤ B)
    (hk : RegionalKernelBudget X s.B B) (ha : AffineBudget X s B)
    (hcut : ∀ x, JetPower 8 (0 : Fin m → ℝ) B 74
      (fun z => X.cutA (X.turnSq (rotateSpins A z V) s.q x)))
    (h : RowOf G ⊕ G') :
    JetPower 8 (0 : Fin m → ℝ) B 80 (fun z => X.affine {s with V := rotateSpins A z V} h) := by
  unfold StepOn.affine
  simp only [← smul_smul]
  change JP B 80 (fun z => X.phys s.B (X.parent (rotateSpins A z V)) (rotateSpins A z V) h +
    ∑ x ∈ X.fixed s.B s.m, X.rowK h x •
      (X.cutA (X.turnSq (rotateSpins A z V) s.q x) • X.coord (rotateSpins A z V) s.q x))
  have hs : JP B 79 (fun z => ∑ x ∈ X.fixed s.B s.m, X.rowK h x •
      (X.cutA (X.turnSq (rotateSpins A z V) s.q x) • X.coord (rotateSpins A z V) s.q x)) :=
    JetPower.weighted (e := 1) _ _ _ (by linarith)
      (fun x _ => JP_smul B (hcut x) (coord_power X s A V B hB hV x) (by linarith))
      (by simpa using ha.rowFixed h)
  exact (phys_parent_power X s A V B hB hV hg hT hc₀ hk h).add hs hB

include hB hV in
theorem mu_power {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (hc₀ : |√X.S.c₀| ≤ B)
    (hk : RegionalKernelBudget X s.B B) (ha : AffineBudget X s B)
    (hcut : ∀ x, JetPower 8 (0 : Fin m → ℝ) B 74
      (fun z => X.cutA (X.turnSq (rotateSpins A z V) s.q x)))
    (x : G) : JetPower 8 (0 : Fin m → ℝ) B 88
      (fun z => X.mu {s with V := rotateSpins A z V} x) := by
  classical
  have hTp (x : G) : JP B 1 (fun z => (X.parent (rotateSpins A z V) x : Amb n)) :=
    hV (X.T.blockOf X.g X.T' x)
  have hA (h : RowOf G ⊕ G') : JP B 80 (fun z => X.affine {s with V := rotateSpins A z V} h) :=
    affine_power X s A V B hB hV hg hT hc₀ hk ha hcut h
  by_cases hx : x ∈ X.free s.B s.m
  · change JP B 88 (fun z => if h : x ∈ X.free s.B s.m then
      tangentMean (X.matD s.B s.m) (X.matC s.B s.m) (fun y => X.parent (rotateSpins A z V) y)
        (fun r => X.affine {s with V := rotateSpins A z V} r) ⟨x, h⟩ else 0)
    simp only [dite_eq_left hx, tangentMean, StepOn.matC, StepOn.matD]
    have hinner (y : X.free s.B s.m) : JP B 81 (fun z =>
        ∑ h : X.rows s.B s.m, X.rowK h y • X.affine {s with V := rotateSpins A z V} h) :=
      JetPower.weighted (e := 1) (Finset.univ : Finset (X.rows s.B s.m)) _ _ (by linarith)
        (fun h _ => hA h)
        (by simpa using ha.col y)
    have hcov : JP B 85 (fun z => ∑ y : X.free s.B s.m, X.covK s.B s.m x y •
        tang (X.parent (rotateSpins A z V) y : Amb n)
          (∑ h : X.rows s.B s.m, X.rowK h y • X.affine {s with V := rotateSpins A z V} h)) :=
      JetPower.weighted (e := 1) (Finset.univ : Finset (X.free s.B s.m)) _ _ (by linarith)
        (fun y _ => JP_tang B (hTp y) (hinner y) hB) (by simpa using ha.cov x)
    have ht := JP_tang B (hTp x) hcov hB
    have hn := JetPower.const_smul (e := 0) (-1 : ℝ) (by norm_num) ht (by linarith)
    simpa using hn
  · change JP B 88 (fun z => if h : x ∈ X.free s.B s.m then
      tangentMean (X.matD s.B s.m) (X.matC s.B s.m) (fun y => X.parent (rotateSpins A z V) y)
        (fun r => X.affine {s with V := rotateSpins A z V} r) ⟨x, h⟩ else 0)
    simp only [dite_eq_right hx]
    exact JetPower.const _ (by simp; positivity)

include hB hV in
theorem affineAt_power {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (hc₀ : |√X.S.c₀| ≤ B)
    (hk : RegionalKernelBudget X s.B B) (ha : AffineBudget X s B)
    (hcut : ∀ x, JetPower 8 (0 : Fin m → ℝ) B 74
      (fun z => X.cutA (X.turnSq (rotateSpins A z V) s.q x)))
    (k : ℕ) (f : (Fin m → ℝ) → G → Amb n)
    (hf : ∀ x, JetPower 8 (0 : Fin m → ℝ) B k (fun z => f z x)) (h : RowOf G ⊕ G') :
    JetPower 8 (0 : Fin m → ℝ) B (max (1 + k) 80 + 1)
      (fun z => X.affineAt {s with V := rotateSpins A z V} (f z) h) := by
  change JP B (max (1 + k) 80 + 1) (fun z =>
    (∑ x ∈ X.free s.B s.m, X.rowK h x • f z x) +
      X.affine {s with V := rotateSpins A z V} h)
  have hsum : JP B (1 + k) (fun z => ∑ x ∈ X.free s.B s.m, X.rowK h x • f z x) :=
    JetPower.weighted (e := 1) _ _ _ (by linarith) (fun x _ => hf x)
      (by simpa using ha.rowFree h)
  exact hsum.add (affine_power X s A V B hB hV hg hT hc₀ hk ha hcut h) hB

end SigmaModel.MarkedJets


