module

public import SigmaModel.Proofs.Exp.BondTerms.MeanJets

/-!
# Summation of the normalized-mean contributions (L1412–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

@[expose] noncomputable def meanRemainder (V : Config G' n) (i : Fin 2) : ℝ :=
  ∑ Y : s.B, X.ker.isoM (Sum.inr Y.val) (rowVal X s.B (i, f)) *
    inner ℝ (coarseD X s.B (fun Y => (V Y : Amb n)) (i, f))
      (mean X (fun x => (s.q x : Amb n)) Y.val - X.chosen (fun _ => none) s.q Y.val)

theorem u_eq_sum (V : Config G' n) :
    (X.quad s.B s.q V).U f =
      ∑ i, (inner ℝ (coarseD X s.B (fun Y => (V Y : Amb n)) (i, f))
        (uResidual X s.B (fun x => (s.q x : Amb n)) (fun Y => (V Y : Amb n)) (i, f)) +
        meanRemainder X s f V i) := by
  rw [u_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [meanRemainder, inner_add_right, inner_sum, real_inner_smul_right]

theorem meanRemainder_smooth {m : ℕ} (A : Fin m → G' → Skew n) (i : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => meanRemainder X s f (rotateSpins A z s.V) i) 0 := by
  unfold meanRemainder
  have hv (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => (rotateSpins A z s.V Y : Amb n)) 0 := (rotation_smooth A s.V Y).contDiffAt
  exact ContDiffAt.sum fun Y _ => contDiffAt_const.mul
    (ContDiffAt.inner ℝ (coarseD_smooth X s.B hv (i, f)) contDiffAt_const)

theorem meanRemainder_jet8 {R : ℝ} {A₀ : ℕ → ℝ} {ε : EdgeCoef}
    (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) {a : Lattice} {o : G'}
    (ha : X.T'.proj a = o) (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
    (hfar : ¬ X.Near s.m 5 (X.g.coarsePlace (liftBond X s f)))
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hGood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hSmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hRoot : X.O.root' = edgeKer ε) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (hCov : X.O.IsCovariant X.g) (hc₀ : X.S.c₀ ≤ 1)
    (hrow : RowLe X.ker.root' R) (hmt : RowLe (kerT X.ker.isoM) R)
    (hR : 0 ≤ R) (hK : 0 ≤ X.Kc) (hu : 0 < X.u') (hu' : X.u' ≤ 2 * X.u)
    (hu8 : 8 * X.u' ≤ 1) (hKu : 3 * X.Kc * X.u ≤ 1 / 2)
    {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (i : Fin 2) :
    Jet8 (fun z => meanRemainder X s f (rotateSpins A z s.V) i)
      (meanBudget R X.Kc * (1 + X.M) ^ 2 * X.u ^ 4 / 2) := by
  let D := (1 + R) * (4000000 * (meanChordBudget X) ^ 2)
  let d := (3 * X.Kc * X.u) ^ 2 / 2 * D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hu₀ : 0 ≤ X.u := by linarith
  let w := fun (z : Fin m → ℝ) => coarseD X s.B
    (fun Y => (rotateSpins A z s.V Y : Amb n)) (i, f)
  let r : RowOf Lattice := (i, liftBond X s f)
  have hterm (Y : s.B) :
      Jet8 (fun z => X.ker.isoM (Sum.inr Y.val) (rowVal X s.B (i, f)) *
        inner ℝ (w z) (mean X (fun x => (s.q x : Amb n)) Y.val -
          X.chosen (fun _ => none) s.q Y.val))
        (|X.ker.isoM (Sum.inr Y.val) (rowVal X s.B (i, f))| * d) := by
    let c := X.ker.isoM (Sum.inr Y.val) (rowVal X s.B (i, f))
    by_cases h : c = 0
    · simpa [c, h] using (Jet8.const (E := Fin m → ℝ) (0 : ℝ))
    · have hc' : X.ker.isoM (Sum.inr Y.val) (r.1, projEdge X r.2) ≠ 0 := by
        simpa [r, rowVal, liftBond_proj, c] using h
      obtain ⟨Z, hZ, hNZ⟩ := m_coarse_lift_nonzero X hg.lawful hc hRoot hex hCov r Y.val hc'
      have hdist : euclNorm (X.g.mat *ᵥ Z - X.g.mat *ᵥ (liftBond X s f).1) ≤ hop X :=
        m_distance X hg.lawful (Sum.inr Z) r hNZ
      have hnear : NearBase X a 1 (X.g.mat *ᵥ Z) := hf.step X hdist
      have hloc := block_defect_local X s f hg hc hM ha hf hfar hB hSmall hK hu₀ hKu Z hnear
      dsimp only at hloc
      rw [hZ] at hloc
      let M := mean X (fun x => (s.q x : Amb n)) Y.val
      let v := X.chosen (fun _ => none) s.q Y.val
      let coeff := ‖M‖ - 1
      obtain ⟨hn, hv, hcoeff, he⟩ := hloc
      have hparent := parent_chord X s f hg.lawful hc hM ha hf hfar hGood hu.le hu'
        Z hnear (by omega)
      rw [hZ] at hparent
      have hv' : ‖v - (s.V o : Amb n)‖ ≤ (32 * (1 + X.M) + 6 * X.Kc) * X.u :=
        (norm_sub_le_norm_sub_add_norm_sub _ (s.V Y.val : Amb n) _).trans
          (by dsimp [v]; nlinarith only [hv, hparent])
      have hj := mean_coarse_jet X s f hg.lawful hc hM ha hf hfar hGood hK hu hu' hu8 hm A hA
        hR hRoot hc₀ hrow v hn hv' i
      have hj' := (hj.smul coeff).mono (show |coeff| * D ≤ d from
        mul_le_mul_of_nonneg_right hcoeff hD)
      have hj'' : Jet8 (fun z => inner ℝ (w z) (M - v)) d := by
        convert hj' using 1
        funext z
        rw [show M - v = coeff • v from he, real_inner_smul_right]
        rfl
      simpa only [smul_eq_mul] using hj''.smul c
  have hsum := Jet8.sum (S := Finset.univ) (fun Y _ => hterm Y)
  have hle : (∑ Y : s.B, |X.ker.isoM (Sum.inr Y.val) (rowVal X s.B (i, f))| * d) ≤ R * d := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    exact sum_abs_bound hmt (rowVal X s.B (i, f)) (fun Y : s.B => Sum.inr Y.val)
      (fun x y h => Subtype.ext (Sum.inr.inj h))
  have heq : R * d = meanBudget R X.Kc * (1 + X.M) ^ 2 * X.u ^ 4 / 2 := by
    unfold meanBudget
    dsimp [d, D, meanChordBudget]
    ring
  exact hsum.mono (hle.trans_eq heq)

end SigmaModel.BondTerms
