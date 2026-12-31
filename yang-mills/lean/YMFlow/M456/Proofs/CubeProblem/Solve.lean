module

public import YMFlow.M456.Proofs.CubeProblem.Proj
public import YMFlow.M456.Proofs.CubeProblem.Variance
public import YMFlow.M456.Proofs.CubeProblem.Support
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Taylor.Taylor18
import YMFlow.Lib.Haar.PK1

/-!
# x.cubeproblem: `∂F ∈ 𝔡_R`, the solution `𝖷_F` and its projection (13:119-125)

* "The gradient~$\partial F$ lies in~$\fd_R$" (13:123): `∂F ∈ 𝔡(μ_m)` by Bochner's formula (x.hsform) for the
  smooth energy `H_m` and the smooth components of `∂F`; the rest is `Support`.
* "By the proof of Lemma l.hs, it is represented by the solution $\mathsf X_F$" (13:121): for every solution
  `𝖷 = H⁻¹∂F` and every `𝖹 ∈ 𝔡(μ)`, `⟨𝖷, 𝖹⟩_𝓗 = E[F ∂*𝖹]`; with the solution `𝖷_F` of Lemma l.hs this gives
  `‖𝖷‖²_𝓗 = var F`, hence `cgm_{*,m} = ‖𝖷_F‖_𝓗^{-2}` (13:125).
* The projection `𝖷_{F,R}` exists (13:121, `Proj`).
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

section Law

variable {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))}

/-- The orthogonal projection onto `𝔡_S` exists, for a law of Subsection s.hs (13:119-121). -/
theorem exists_isHSProjOn (hμ : HS.IsLaw μ) (S : Set (Link (Torus L)))
    {X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} (hX : InFd μ X) :
    ∃ Y, IsHSProjOn μ S X Y := by
  haveI := hμ.1
  obtain ⟨gX, GX, hwX⟩ := exists_wit hX
  obtain ⟨uX, huX⟩ := hwX.exists_vec
  obtain ⟨w, ⟨Y, gY, GY, hm, hd, he, hG, hS, hw⟩, horth⟩ := exists_proj hμ S uX
  have hwY : Wit μ Y gY GY := ⟨⟨hm, hd.1, ⟨gY, hd⟩, ⟨GY, he, hG⟩⟩, hd, he, hG⟩
  refine ⟨Y, hμ, hX, ⟨hwY.1, hS.1, hS.2⟩, fun Z hZ => ?_⟩
  obtain ⟨gZ, GZ, hwZ⟩ := exists_wit hZ.1
  obtain ⟨uZ, huZ⟩ := hwZ.exists_vec
  have hz : uZ ∈ Wsub μ S := ⟨Z, gZ, GZ, hZ.1.1, hwZ.2.1, hwZ.2.2.1, hwZ.2.2.2, ⟨hZ.2.1, hZ.2.2⟩, huZ⟩
  rw [hsInner_wit hμ (hwX.sub hwY) hwZ (ae_emb_sub huX hw) huZ]
  exact horth uZ hz

/-- For a solution `𝖷 = H⁻¹∂F` of a smooth `F` and `𝖹 ∈ 𝔡(μ)`: `⟨𝖷, 𝖹⟩_𝓗 = E[F ∂*𝖹]` (13:121). -/
theorem Bfull_solution {f : Field (Torus L) (SU N) → ℝ} (hf : HS.IsSmooth f)
    {X Z : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} (hX : HS.IsInverse μ (HS.grad f) X)
    {gX gZ : Field (Torus L) (SU N) → ℝ} {GX GZ : Field (Torus L) (SU N) → TwoForm L N}
    (hwX : Wit μ X gX GX) (hwZ : Wit μ Z gZ GZ) {uX uZ : Lp (Fx (Link (Torus L)) N) 2 μ}
    (huX : (uX : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X gX GX)
    (huZ : (uZ : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb Z gZ GZ) :
    Bfull μ uX uZ = ∫ U, f U * gZ U ∂μ := by
  rw [Bfull_emb huX huZ, hX.2.2.2 Z hwZ.1 gX GX gZ GZ hwX.2.1 hwX.2.2.1 hwX.2.2.2 hwZ.2.1 hwZ.2.2.1
    hwZ.2.2.2]
  exact hwZ.2.1.2.2 f hf

end Law

variable {ε : ℝ} {K : Construction N ε}

/-- `∂F ∈ 𝔡_R` (13:123): Bochner's formula (x.hsform) at the smooth energy `H_m`. -/
theorem inFdOn_grad (hForm : M2.HSForm.Stmt N) (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ}
    (hR : 1 ≤ R) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ)) :
    InFdOn (F.law m hm) (internalLinks (centredCubeT R)) (gradField plaqRho) := by
  have hf := Lib.Haar.isSmooth_plaqRho (N := N) (F.side m)
  have hcomp : ∀ a : HS.VecIdx (Link (Torus (F.side m))) N,
      HS.IsSmooth (fun U => inner ℝ (gradField plaqRho U a.1) (lieBasis N a.2)) := fun a => by
    have e : (fun U => inner ℝ (gradField plaqRho U a.1) (lieBasis N a.2)) = vD plaqRho a :=
      funext fun U => cmp_grad hf U a
    rw [e]
    exact isSmooth_vD hf a
  obtain ⟨hsup, hdep⟩ := gradField_plaqRho_support (N := N) hL hR
  exact ⟨(hForm.2.2.2.2.2.1 _ (F.law m hm) (F.energyAt m hm) (Lib.Haar.isSmooth_energyAt F m hm)
    (YMFlow.Lib.Misc.isProbabilityMeasure_law F m hm) (Lib.Haar.law_eq F m hm) _ hcomp).1, hsup, hdep⟩

/-- The facts of Lemma l.hs at `μ_m` and `F = ρ(U(p))`: a solution `𝖷_F = H⁻¹∂F` with
`∂*𝖷_F = F - E F`, `d𝖷_F = 0`, and `E[F (F - E F)] = var F`. -/
theorem exists_XF (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ)
    (hm : F.Def m) :
    ∃ Xf, HS.IsInverse (F.law m hm) (HS.grad plaqRho) Xf ∧
      Wit (F.law m hm) Xf (fun U => plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) 0 ∧
      ∫ U, plaqRho U * (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ∂(F.law m hm) =
        ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2 ∂(F.law m hm) := by
  have hlaw := isLaw_law hC F m hm
  haveI := hlaw.1
  obtain ⟨Xf, _, hXf, hd, he, _, hval, _, _, _, _, _, _, _, _, hsm, _⟩ :=
    hB (Link (Torus (F.side m))) (F.law m hm) hlaw plaqRho (memLp_plaqRho _)
  refine ⟨Xf, (hsm (Lib.Haar.isSmooth_plaqRho _)).1, ⟨hXf, hd, he, MemLp.zero⟩, ?_⟩
  simp only [HS.twoNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero] at hval
  linarith

/-- Every solution `𝖷 = H⁻¹∂F` at `μ_m` has `‖𝖷‖²_𝓗 = var_m F` (13:125). -/
theorem Bfull_solution_self (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K)
    (m : ℕ) (hm : F.Def m) {X : Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N)}
    (hX : HS.IsInverse (F.law m hm) (HS.grad plaqRho) X) {gX : Field (Torus (F.side m)) (SU N) → ℝ}
    {GX : Field (Torus (F.side m)) (SU N) → TwoForm (F.side m) N} (hwX : Wit (F.law m hm) X gX GX)
    {uX : Lp (Fx (Link (Torus (F.side m))) N) 2 (F.law m hm)}
    (huX : (uX : Field (Torus (F.side m)) (SU N) → Fx (Link (Torus (F.side m))) N) =ᵐ[F.law m hm]
      emb X gX GX) :
    Bfull (F.law m hm) uX uX =
      ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2 ∂(F.law m hm) := by
  have hf := Lib.Haar.isSmooth_plaqRho (N := N) (F.side m)
  obtain ⟨Xf, hXf, hwf, hvar⟩ := exists_XF hB hC F m hm
  obtain ⟨uf, huf⟩ := hwf.exists_vec
  rw [Bfull_solution hf hX hwX hwX huX huX, ← Bfull_solution hf hXf hwf hwX huf huX,
    Bfull_symm, Bfull_solution hf hX hwX hwf huX huf, hvar]

/-- Conjunct 4: every solution has `‖𝖷‖_𝓗 > 0` and `cgm_{*,m} = ‖𝖷‖_𝓗^{-2}` (13:125). -/
theorem solution_norm (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K)
    (m : ℕ) (hm : F.Def m) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ))
    (X : Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N))
    (hX : IsSolutionXF (F.law m hm) plaqRho X) :
    0 < hsNorm (F.law m hm) X ∧
      F.cgmStar m hm = ENNReal.ofReal (hsNorm (F.law m hm) X ^ 2)⁻¹ := by
  have hlaw := isLaw_law hC F m hm
  obtain ⟨hv, hstar⟩ := cgmStar_eq hB hC F m hm hL
  obtain ⟨gX, GX, hwX⟩ := exists_wit hX.2.2.1
  obtain ⟨uX, huX⟩ := hwX.exists_vec
  have hn : hsNorm (F.law m hm) X ^ 2 =
      ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2 ∂(F.law m hm) := by
    rw [hsNorm_sq_wit hlaw hwX huX]
    exact Bfull_solution_self hB hC F m hm hX hwX huX
  refine ⟨?_, by rw [hstar, hn, one_div]⟩
  have h0 : 0 ≤ hsNorm (F.law m hm) X := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at hn
    linarith [hn]

end YMFlow.M456.Proofs.CubeProblem
