module

public import SigmaModel.Proofs.Exp.BondTerms.BondBudget

/-!
# BondTermsSmall (L1352–L1355, L1407–L1416)
The quadratic branch, the linear cancellations and the fourth-order normalization term,
with uniform constants in the regular-step class.
-/

public section

namespace SigmaModel

open BondTerms ObsTorus
open scoped Matrix

/-- The separate unassigned bond terms of L1352–L1355. -/
theorem BondTermsSmall.proof_of (hLarge : LargeStep.Stmt) : BondTermsSmall.Stmt := by
  intro n Cl hn hCl
  have hb : 0 < Cl.B := hCl.B_pos
  have hc : 0 < Cl.c := hCl.c_pos
  obtain ⟨P₀, hLarge⟩ := hLarge n 1 Cl hn
  refine ⟨2, 2, P₀, fun L hL σ a => ?_⟩
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc hKc => ?_⟩⟩
  let R : ℝ := Cl.B * (5 * L + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let Cn := 8000000 * (Cl.B * (4 * Cl.B + 4) * Real.exp (3 * Cl.c)) ^ 2
  let Cu := uTailBudget 1 R * Real.exp (4 * Cl.c)
  let Cz := zBudget 1 R * Real.exp (4 * Cl.c)
  let Cm := meanBudget R Kc
  have hCn : 0 ≤ Cn := by dsimp [Cn]; positivity
  have hCu : 0 ≤ Cu := by dsimp [Cu, uTailBudget, coarseBudget, uLinearBudget]; positivity
  have hCz : 0 ≤ Cz := by dsimp [Cz, zBudget, coarseBudget, zLinearBudget]; positivity
  have hCm : 0 ≤ Cm := by dsimp [Cm, meanBudget]; positivity
  let K : ℝ := 1 + 32 + 5000 * L + 12 * Kc + 1000000 * (5 * L) / Cl.c + Cn + Cu + Cz + Cm
  have hK32 : 32 ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hK : 1 ≤ K := by linarith
  have hK5000 : 5000 * (L : ℝ) ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith
  have hKc' : 12 * Kc ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hKr : 1000000 * (5 * (L : ℝ)) / Cl.c ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hKcn : Cn ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hKcu : Cu ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hKcz : Cz ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hKcm : Cm ≤ K := by
    dsimp [K]
    have h₁ : 0 ≤ 1000000 * (5 * (L : ℝ)) / Cl.c := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hLarge⟩ := hLarge P hP L hL K hK
  refine ⟨H₀, fun H hH k hk X₀ hX₀ => ?_⟩
  have hXL := hLarge H hH σ a W Kc k hk X₀ hX₀
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg
  subst X₀
  obtain ⟨ε, κ₀, C₀, hS, hOps, _⟩ := hX₀.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hc₀' : X.S.c₀ ≤ 1 := hc₀ ▸ hCl.c₀_lt.le
  have hex : X.O.IsExact unitStep unitStep X.S.c₀ := hc₀ ▸ hOps.exact
  have hg := hOps.grid.lawful
  have hSide : (X.g.side : ℝ) ≤ 5 * L := by
    have hh : X.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
    exact_mod_cast hh
  have hM : 1000 * (X.g.side : ℝ) ≤ X.M := by linarith [hXL.range.1]
  have hM10 : 10 * (X.g.side : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have hKr' : 1000000 * (X.g.side : ℝ) / Cl.c ≤ K :=
    (div_le_div_of_nonneg_right (by gcongr) hCl.c_pos.le).trans hKr
  have hrow : rowBudget X.g Cl.B ≤ R := by unfold rowBudget; dsimp [R]; gcongr
  let t := tailRate X.g Cl.c (cutRange X.M)
  have ht : 0 ≤ t := by dsimp [t, tailRate]; positivity
  have hcut : OtherCutBounds X.O X.cutO R t :=
    (other_cut_bounds (s := cutRange X.M) hg hCl.c_pos.le hCl.B_pos.le hOps.bounded).mono hrow ht hR
  have hu := scale_u' X hK32 hXL
  have hKscale : 3 * X.Kc * X.u ≤ 1 / 2 :=
    scale_Kc X hK (by rw [hX₀.scaleK]; linarith) (by rw [hX₀.scaleK]; exact hKc') hXL
  have hKcX : 0 ≤ X.Kc := by rw [hX₀.scaleK]; linarith
  have hBudget := bond_budget_le X hR hK hCl.c_pos hg hXL hKcX hc₀' hKr' hKcu hKcz
    (by rw [hX₀.scaleK]; exact hKcm)
  intro s o U ρ hU hGood hSmall f hf hfar
  obtain ⟨z, hz, hza⟩ := bond_anchor X s.B f 0 o hf
  have hnear : NearBase X z 0 (X.g.mat *ᵥ (liftBond X s f).1) := by
    change euclNorm (X.T'.lift f.val.1 - z) ≤ 2 at hza
    unfold NearBase liftBond
    rw [← Matrix.mulVec_sub, norm_mat hg]
    simpa only [Nat.cast_zero, zero_mul, add_zero, mul_comm] using
      mul_le_mul_of_nonneg_left hza (Nat.cast_nonneg (α := ℝ) X.g.side)
  have hlocal := bond_local X s f hOps.grid hReg.coarse hM hz hnear hfar hU hGood hSmall
    hOps.step.2.2.2.1 hOps.step.2.2.2.2 hex hOps.covariant hOps.step.2.2.1 hOps.bounded
    hcut hR ht hCl.c_pos.le hCl.B_pos.le hc₀' hKcX hu.1 hXL.ratioU.2.2 hu.2 hKscale
  refine ⟨quad_C X s.B s.q s.V f, jet_mono hlocal.1 hBudget.1, jet_mono hlocal.2 hBudget.2, ?_⟩
  intro i
  have hN := defect_jet X s.B hg hCl.c_pos.le hCl.B_pos.le hOps.bounded hex
    hOps.step.2.2.2.2 hOps.covariant hM10 hu.1 hu.2 s.q s.V (Sum.inl (i, f)) o
    (bond_anchor X s.B f i o hf) hU
  apply jet_mono hN
  refine (defect_budget_le X hCl.c_pos hCl.B_pos.le hK (Nat.succ_le_of_lt hg.side_pos)
    hKr' hc₀').trans ?_
  have hbig : 1 ≤ X.big := hXL.normal.big
  calc
    _ ≤ K * Real.exp (-(X.M : ℝ) / K) :=
      mul_le_mul_of_nonneg_right hKcn (Real.exp_pos _).le
    _ ≤ K * X.big ^ 2 * Real.exp (-(X.M : ℝ) / K) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hbig))
        (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (mul_nonneg (by linarith) (by positivity))

end SigmaModel
