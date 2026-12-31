module

public import YMFlow.M456.Proofs.MovingMoments.Rate
public import YMFlow.M456.Proofs.MovingMoments.PartII
public import YMFlow.Lib.Misc.Misc10

/-!
# l.movingmoments: parts (i) and (ii) at one level (13:291-297)

`LvlData`: the facts of a level (`LevelHyp`), the filtered linear solution at `r = 4s` (`LinHyp`) and the
numbers of `s = ⌊α^{θ₀}⌋`. They give the moments of part (i) in the form of the statement, with the
Gaussian moments (second moments from the library, Wick's formula `Wick4` for the coordinates), and part (ii).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- Wick's formula for the coordinates of a field (13:295). -/
def Wick4 {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop :=
  ∀ x y z u : Link ℤ × LieIdx N,
    Integrable (fun ω => coordOf (A ω) x * coordOf (A ω) y * coordOf (A ω) z * coordOf (A ω) u) P ∧
    ∫ ω, coordOf (A ω) x * coordOf (A ω) y * coordOf (A ω) z * coordOf (A ω) u ∂P =
      Γ x y * Γ z u + Γ x z * Γ y u + Γ x u * Γ y z

section Gaussian

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {A : Ω₀ → Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- The second moments of the coordinates (library `yc_second`). -/
theorem gauss_second (hA : IsCentredGaussianField P A Γ) (x y : Link ℤ × LieIdx N) :
    Integrable (fun ω => coordOf (A ω) x * coordOf (A ω) y) P ∧
    ∫ ω, coordOf (A ω) x * coordOf (A ω) y ∂P = Γ x y :=
  ⟨(YMFlow.Lib.Misc.yc_memLp hA x.1 x.2).integrable_mul (YMFlow.Lib.Misc.yc_memLp hA y.1 y.2),
    YMFlow.Lib.Misc.yc_second hA x.1 y.1 x.2 y.2⟩

theorem testField_supp (q : Plaq ℤ) (ξ : Lie N) {S : Finset (Link ℤ)} (hS : ∀ k, q.links k ∈ S) :
    ∀ e ∉ S, testField q ξ e = 0 := fun e he => by
  have : e ∉ Finset.univ.image q.links := fun h => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact he (hS k)
  simp only [testField, YMFlow.Lib.Torus.curlTest_support q e this, zero_smul]

/-- `E_G[⟨f,A⟩⟨f',A⟩] = ⟨f, C f'⟩` for two test fields. -/
theorem gauss_pair {Cv : Kern} (hA : IsCentredGaussianField P A (scalarCov Cv)) (q q' : Plaq ℤ) (ξ ξ' : Lie N) :
    Integrable (fun ω => lieInner (testField q ξ) (A ω) * lieInner (testField q' ξ') (A ω)) P ∧
    ∫ ω, lieInner (testField q ξ) (A ω) * lieInner (testField q' ξ') (A ω) ∂P =
      lieInner (testField q ξ) (Cv.act (testField q' ξ')) :=
  gauss_two (S := Finset.univ.image q.links ∪ Finset.univ.image q'.links)
    (testField_supp q ξ fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    (testField_supp q' ξ' fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    (gauss_second hA)

/-- The Gaussian covariance is symmetric. -/
theorem gauss_symm {Cv : Kern} (hA : IsCentredGaussianField P A (scalarCov Cv)) (q q' : Plaq ℤ) (ξ ξ' : Lie N) :
    lieInner (testField q ξ) (Cv.act (testField q' ξ')) = lieInner (testField q' ξ') (Cv.act (testField q ξ)) := by
  rw [← (gauss_pair hA q q' ξ ξ').2, ← (gauss_pair hA q' q ξ' ξ).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

end Gaussian

/-- `|E₄ - G₄| ≤ e + 3be₂` from the recursion, the pairs and the bounds of the covariances. -/
theorem wick_combine {E4 M12 M13 M23 G01 G02 G03 G12 G13 G23 e e₂ b : ℝ}
    (h : |E4 - (G01 * M23 + G02 * M13 + G03 * M12)| ≤ e) (h23 : |M23 - G23| ≤ e₂) (h13 : |M13 - G13| ≤ e₂)
    (h12 : |M12 - G12| ≤ e₂) (h1 : |G01| ≤ b) (h2 : |G02| ≤ b) (h3 : |G03| ≤ b) :
    |E4 - (G01 * G23 + G02 * G13 + G03 * G12)| ≤ e + 3 * (b * e₂) := by
  have k1 : |G01 * (M23 - G23)| ≤ b * e₂ := by rw [abs_mul]; exact mul_le_mul h1 h23 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have k2 : |G02 * (M13 - G13)| ≤ b * e₂ := by rw [abs_mul]; exact mul_le_mul h2 h13 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have k3 : |G03 * (M12 - G12)| ≤ b * e₂ := by rw [abs_mul]; exact mul_le_mul h3 h12 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have e1 : E4 - (G01 * G23 + G02 * G13 + G03 * G12) = (E4 - (G01 * M23 + G02 * M13 + G03 * M12)) +
      G01 * (M23 - G23) + G02 * (M13 - G13) + G03 * (M12 - G12) := by ring
  rw [e1]
  rw [abs_le] at h k1 k2 k3 ⊢
  constructor <;> linarith [h.1, h.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

/-- The data at one level for `s = ⌊α^{θ₀}⌋` and `r = 4s`. -/
structure LvlData (μ : Measure (Field (Torus L) (SU N))) (H : Field (Torus L) (SU N) → ℝ)
    (Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ) (α : ℝ) (Cv Kk : Kern) (B Cr V₁ : ℝ)
    (s : ℕ) (ft : Plaq ℤ → LieIdx N → Field ℤ (Lie N)) (Cl Λ lam : ℝ) : Prop where
  h : LevelHyp μ H Mq α Cv Kk B Cr V₁
  hl : LinHyp Cv Kk (4 * s) ft Cl Λ
  hV : 0 ≤ V₁
  hCl : 0 ≤ Cl
  hlam : 0 ≤ lam
  hΛ : Λ ≤ lam * (s : ℝ) ^ 4
  hs : 1 ≤ s
  hη : (s : ℝ) ^ 18 * α ^ (-(1 / 2 : ℝ)) ≤ 1
  hL : 80 * s < (L : ℕ)
  hinv : (s : ℝ)⁻¹ ≤ 2 * α ^ (-theta0)
  hfl : α ^ theta0 < s + 1

/-- The constants: `c₁ = K₁^{1/2}`, `c₂ = 5λ₀C_r + C_l`, `K₂ = c₁B + c₂`, `K₄`. -/
def kc₁ (N : ℕ) (Cl V₁ Cr lam : ℝ) : ℝ := Real.sqrt (rK₁ N Cl V₁ Cr lam)

def kc₂ (Cl Cr lam : ℝ) : ℝ := 5 * lam * Cr + Cl

def kK₂ (N : ℕ) (B Cl V₁ Cr lam : ℝ) : ℝ := kc₁ N Cl V₁ Cr lam * B + kc₂ Cl Cr lam

def kK₄ (N : ℕ) (B Cl V₁ Cr lam : ℝ) : ℝ :=
  kK₂ N B Cl V₁ Cr lam + kc₁ N Cl V₁ Cr lam * B ^ 3 + 3 * kc₂ Cl Cr lam * B ^ 2 +
    3 * ((B ^ 2 + kK₂ N B Cl V₁ Cr lam) * kK₂ N B Cl V₁ Cr lam)

section Data

variable {μ : Measure (Field (Torus L) (SU N))} {H : Field (Torus L) (SU N) → ℝ}
  {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} {α : ℝ} {Cv Kk : Kern} {B Cr V₁ : ℝ}
  {s : ℕ} {ft : Plaq ℤ → LieIdx N → Field ℤ (Lie N)} {Cl Λ lam : ℝ}

theorem LvlData.kc₂_nonneg (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) : 0 ≤ kc₂ Cl Cr lam := by
  have := d.h.hCr; have := d.hlam; have := d.hCl; unfold kc₂; positivity

theorem LvlData.kK₂_nonneg (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) : 0 ≤ kK₂ N B Cl V₁ Cr lam := by
  have := d.kc₂_nonneg; have := d.h.hB; unfold kK₂ kc₁; positivity

theorem LvlData.kK₄_nonneg (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) : 0 ≤ kK₄ N B Cl V₁ Cr lam := by
  have := d.kc₂_nonneg; have := d.kK₂_nonneg; have := d.h.hB; unfold kK₄ kc₁; positivity

theorem LvlData.inCube_of_within (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) {q : Plaq ℤ}
    (hq : PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) q) : PlaqWithin (InCube 0 s) q := by
  have key : ∀ x : Pt ℤ, (∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) → InCube 0 s x := fun x hx k => by
    have h1 : ((|x k| : ℤ) : ℝ) < (s : ℝ) + 1 := (hx k).trans_lt d.hfl
    have h2 : |x k| < (s : ℤ) + 1 := by exact_mod_cast h1
    simp only [Pi.zero_apply, sub_zero]
    omega
  exact fun k => ⟨key _ (hq k).1, key _ (hq k).2⟩

/-- x.sixth (13:203, "they do not depend on~$r$"): the variable at the radius `r` is that at `4s`. -/
theorem LvlData.rooted (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L)) {r : ℕ}
    (hr : 1 ≤ r) (hrL : 4 * r < (L : ℕ)) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q)
    (hqs : PlaqWithin (InCube 0 s) q) (U : Field (Torus L) (SU N)) :
    rootedPlaq α z r U (plaqAt z q) = rootedPlaq α z (4 * s) U (plaqAt z q) := by
  have hs := d.hs
  have hL := d.hL
  have h1 : 1 ≤ min r (4 * s) := le_min hr (by omega)
  have h4 : 4 * min r (4 * s) < (L : ℕ) := by omega
  have hq' : PlaqWithin (InCube 0 (min r (4 * s))) q := by
    rcases le_total r (4 * s) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; exact plaqWithin_mono (by omega) hqs
  have T := (d.h.hT.1 L z (min r (4 * s)) h1 h4).2.2.1
  rw [(T r α U (min_le_left _ _) hrL).2 q hq', (T (4 * s) α U (min_le_right _ _) (by omega)).2 q hq']

/-- The second moment of `Z` at the radius `4s` (13:291-295): `|E[Z⁰Z¹] - ⟨f¹, C f⁰⟩| ≤ K₂/s`. -/
theorem LvlData.pairZ (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L)) {q₀ q₁ : Plaq ℤ}
    (hq₀ : PlaqWithin (InCube 0 s) q₀) (hq₁ : PlaqWithin (InCube 0 s) q₁) (a₀ a₁ : LieIdx N) :
    |∫ U, Zq α z (4 * s) q₀ a₀ U * Zq α z (4 * s) q₁ a₁ U ∂μ -
        lieInner (testField q₁ (lieBasis N a₁)) (Cv.act (testField q₀ (lieBasis N a₀)))| ≤
      kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := by
  have hs := d.hs
  have hL := d.hL
  have hh : ∀ {q}, PlaqWithin (InCube 0 s) q → PlaqWithin (InCube 0 (4 * s / 2)) q :=
    fun h => plaqWithin_mono (by omega) h
  have h2 := d.h.two d.hl z (by omega) (by omega) (hh hq₀) (hh hq₁) a₀ a₁
  have hΛ0 := d.hl.Λ_nonneg q₀ a₀
  have r1 := sqrt_resB_le (N := N) d.hs d.h.hα d.hη d.hCl d.hV d.h.hCr d.hlam hΛ0 d.hΛ
  have r2 := lin_err_le d.hs d.h.hα d.hη d.hCl d.h.hCr hΛ0 d.hΛ
  refine h2.trans ?_
  have hB := d.h.hB
  have : Real.sqrt (resB N (4 * s) α Cl V₁ Λ (Cr * (1 + ((4 * s : ℕ) : ℝ)) * α ^ (-(1 / 2 : ℝ)))) * B ≤
      kc₁ N Cl V₁ Cr lam * (s : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_right r1 hB
  unfold kK₂ kc₂
  nlinarith

/-- `‖Z‖₂ ≤ B`. -/
theorem LvlData.lpLe_two (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 s) q) (a : LieIdx N) : LpLe μ 2 (Zq α z (4 * s) q a) B := by
  haveI := d.h.hprob
  have hs := d.hs
  have hL := d.hL
  exact lpLe_exp_mono (by norm_num) (lpLe_Zq (d.h.hZ z (4 * s) (by omega) (by omega) q
    (plaqWithin_mono (by omega) hq)) a)

/-- **Part (i) for pairs at one level** (13:295, `l = 2`), in the form of the statement. -/
theorem LvlData.pair (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    (hA : IsCentredGaussianField P A (scalarCov Cv)) {r : ℕ} (hr : 1 ≤ r) (hrL : 4 * r < (L : ℕ))
    {q q' : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) (hq' : PlaqWithin (InCube 0 r) q')
    (hqs : PlaqWithin (InCube 0 s) q) (hqs' : PlaqWithin (InCube 0 s) q') (a a' : LieIdx N) :
    Integrable (fun U => inner ℝ (rootedPlaq α z r U (plaqAt z q)) (lieBasis N a) *
      inner ℝ (rootedPlaq α z r U (plaqAt z q')) (lieBasis N a')) μ ∧
    Integrable (fun ω => lieInner (testField q (lieBasis N a)) (A ω) *
      lieInner (testField q' (lieBasis N a')) (A ω)) P ∧
    |∫ U, inner ℝ (rootedPlaq α z r U (plaqAt z q)) (lieBasis N a) *
        inner ℝ (rootedPlaq α z r U (plaqAt z q')) (lieBasis N a') ∂μ -
      ∫ ω, lieInner (testField q (lieBasis N a)) (A ω) *
        lieInner (testField q' (lieBasis N a')) (A ω) ∂P| ≤ kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := by
  haveI := d.h.hprob
  have e : (fun U => inner ℝ (rootedPlaq α z r U (plaqAt z q)) (lieBasis N a) *
      inner ℝ (rootedPlaq α z r U (plaqAt z q')) (lieBasis N a')) =
      fun U => Zq α z (4 * s) q a U * Zq α z (4 * s) q' a' U := by
    funext U
    rw [Zq, Zq, d.rooted z hr hrL hq hqs U, d.rooted z hr hrL hq' hqs' U]
  obtain ⟨hgi, hgv⟩ := gauss_pair hA q q' (lieBasis N a) (lieBasis N a')
  rw [e, hgv, gauss_symm hA]
  exact ⟨integrable_of_continuous ((continuous_Zq _ _ _ _ _).mul (continuous_Zq _ _ _ _ _)) μ, hgi,
    d.pairZ z hqs hqs' a a'⟩

end Data

end YMFlow.M456.Proofs.MovingMoments
