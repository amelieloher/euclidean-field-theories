module

public import YMFlow.Lib.Critical.Critical10
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Resolvent.PK2
public import YMFlow.Lib.Taylor.XT1

/-!
# l.insert, helper: the commutator `𝒢^χ` in transport frames

`𝔄 = 𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)` (`Ak`) has `𝔄(t)(e,e') = Σ_{x ∈ ∂e}(χ_R(x - m_{e'}) - χ_R(m_e - m_{e'}))𝒟(t)(e,x)ℳ̇(t)(x,e')`
(`Ga`). In transport frames, with `z = m_e - m_{e'}`, `i = e₂`, `i' = e'₂`, `h = ½e_i`, the two terms are
`±E(±ℓ_i(z)t/4)P(m₁,m₂)(z ± h)` (`ℓ_i(z)` is four times the flux of the triangle `m_{e'}, m_e, m_e ± h`), so
`[t^j]frame 𝔄(e,e') = S_j(i,i',z)A^j` (`Sg`). The coefficients of `𝔄` are multiples of `A^n`, so the frame of `𝔄*`
at `(e,e')` is the transpose of the frame of `𝔄` at `(e',e)`, and `[t^j]frame 𝒢^χ = (S_j(i,i',z) +
(-1)^jS_j(i',i,-z))A^j`. `[t^j]G̊^χ = g_j A^j` (`gG`, with `χ^{⟨1⟩}|z|⁻² = R⁻²χ'`). Since `χ_R(z ± h) = χ_R(z)` for
`|z| ≤ R - 1` (both one) and for `|z| ≥ 2R + 1` (both zero), `𝔄` vanishes there: the support clause and the decay
of `𝒢^χ` at `|z| ≤ R/2` and `|z| ≥ 3R`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

variable {N : ℕ}

/-! ## Notation -/

/-- `h_i = ½e_i`. -/
def hv (i : Dir) : Dir → ℝ := (1 / 2 : ℝ) • Pi.single i 1

/-- `ℓ_i(z) = z₀[i = 1] - z₁[i = 0]`. -/
def ell (i : Dir) (z : Dir → ℝ) : ℝ := (if i = 1 then z 0 else 0) - (if i = 0 then z 1 else 0)

/-- `S_j(i,i',z) = Σ_{s = ±1} s(χ_R(z + sh) - χ_R(z)) ec(sℓ_i(z)/4, m₁(i',z + sh), m₂(i',z + sh), j)`. -/
def Sg (χ : ℝ → ℝ) (R : ℝ) (j : ℕ) (i i' : Dir) (z : Dir → ℝ) : ℝ :=
  (chiR χ R (z + hv i) - chiR χ R z) * YMFlow.Lib.Critical.ec (ell i z / 4) (YMFlow.Lib.Critical.m1 i' (z + hv i)) (YMFlow.Lib.Critical.m2 i' (z + hv i)) j -
    (chiR χ R (z - hv i) - chiR χ R z) * YMFlow.Lib.Critical.ec (-(ell i z / 4)) (YMFlow.Lib.Critical.m1 i' (z - hv i)) (YMFlow.Lib.Critical.m2 i' (z - hv i)) j

/-- `[t^j]G̊^χ = g_j A^j`. -/
def gG (χ : ℝ → ℝ) (R : ℝ) (j : ℕ) (i i' : Dir) (z : Dir → ℝ) : ℝ :=
  YMFlow.Lib.Critical.ec 0 (YMFlow.Lib.Laplace.kap * (deriv χ (esq z / R ^ 2) / R ^ 2) * (z i * perpV z i' - perpV z i * z i'))
    (-(YMFlow.Lib.Laplace.kap * (deriv χ (esq z / R ^ 2) / R ^ 2) * (esq z * z i * z i' / 12))) j

/-- `𝔄 = 𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)`. -/
def Ak (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  (Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
    ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)

theorem GchiKer_eq (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) : GchiKer χ X R = Ak χ X R + (Ak χ X R).adj := rfl

/-- `𝔄(t)(e,e')`. -/
def Ga (χ : ℝ → ℝ) (X : Lie N) (R t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)),
    (chiR χ R (ptR x - midpt e') - chiR χ R (midpt e - midpt e')) • (YMFlow.Lib.Taylor.Dm X t e x * YMFlow.Lib.Critical.Mt X t x e')

theorem smoothM_Ga (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (e e' : Link ℤ) : YMFlow.Lib.Taylor.SmoothM fun t => Ga χ X R t e e' :=
  YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => YMFlow.Lib.Taylor.SmoothM.smul contDiff_const ((YMFlow.Lib.Taylor.smoothM_Dm X e x).mul (YMFlow.Lib.Critical.smoothM_Mt X x e'))

theorem Ak_tcM (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (n : Fin 3) (e e' : Link ℤ) :
    Ak χ X R n e e' = YMFlow.Lib.Taylor.tcM n (fun t => Ga χ X R t e e') := by
  have hn : (n : ℕ) ≤ 2 := by omega
  have h1 : (Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) n e e' =
      YMFlow.Lib.Taylor.tcM n (fun t => ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)),
        YMFlow.Lib.Taylor.Dm X t e x * (chiR χ R (ptR x - midpt e') • YMFlow.Lib.Critical.Mt X t x e')) :=
    YMFlow.Lib.Taylor.mul_eq_tcM _ _ e e' (fun t x => YMFlow.Lib.Taylor.Dm X t e x) (fun t x => chiR χ R (ptR x - midpt e') • YMFlow.Lib.Critical.Mt X t x e')
      {e.1, e.tgt} (fun n x => YMFlow.Lib.Taylor.Dker0_eq X n e x)
      (fun n x => by
        show chiR χ R (ptR x - midpt e') • MdotKer X n x e' = _
        rw [YMFlow.Lib.Critical.MdotKer_tcM, YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Critical.smoothM_Mt X x e') (by omega)])
      (fun x => YMFlow.Lib.Taylor.smoothM_Dm X e x) (fun x => YMFlow.Lib.Taylor.SmoothM.smul contDiff_const (YMFlow.Lib.Critical.smoothM_Mt X x e'))
      (fun x hx => Or.inl fun t => YMFlow.Lib.Taylor.Dm_eq_zero' X t hx) n
  have h2 : (Dker0 X).mul (MdotKer X) n e e' =
      YMFlow.Lib.Taylor.tcM n (fun t => ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.Dm X t e x * YMFlow.Lib.Critical.Mt X t x e') :=
    YMFlow.Lib.Taylor.mul_eq_tcM _ _ e e' (fun t x => YMFlow.Lib.Taylor.Dm X t e x) (fun t x => YMFlow.Lib.Critical.Mt X t x e') {e.1, e.tgt}
      (fun n x => YMFlow.Lib.Taylor.Dker0_eq X n e x) (fun n x => YMFlow.Lib.Critical.MdotKer_tcM X n x e') (fun x => YMFlow.Lib.Taylor.smoothM_Dm X e x)
      (fun x => YMFlow.Lib.Critical.smoothM_Mt X x e') (fun x hx => Or.inl fun t => YMFlow.Lib.Taylor.Dm_eq_zero' X t hx) n
  have hs1 : YMFlow.Lib.Taylor.SmoothM fun t => ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)),
      YMFlow.Lib.Taylor.Dm X t e x * (chiR χ R (ptR x - midpt e') • YMFlow.Lib.Critical.Mt X t x e') :=
    YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (YMFlow.Lib.Taylor.smoothM_Dm X e x).mul (YMFlow.Lib.Taylor.SmoothM.smul contDiff_const (YMFlow.Lib.Critical.smoothM_Mt X x e'))
  have hs2 : YMFlow.Lib.Taylor.SmoothM fun t => ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.Dm X t e x * YMFlow.Lib.Critical.Mt X t x e' :=
    YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (YMFlow.Lib.Taylor.smoothM_Dm X e x).mul (YMFlow.Lib.Critical.smoothM_Mt X x e')
  show (Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) n e e' -
    chiR χ R (midpt e - midpt e') • (Dker0 X).mul (MdotKer X) n e e' = _
  rw [h1, h2, ← YMFlow.Lib.Taylor.tcM_smul_const _ hs2 hn, ← YMFlow.Lib.Taylor.tcM_sub' hs1 (YMFlow.Lib.Taylor.SmoothM.smul contDiff_const hs2) hn]
  congr 1
  funext t
  simp only [Ga, Finset.smul_sum, ← Finset.sum_sub_distrib, Matrix.mul_smul, sub_smul]

/-! ## The two terms -/

theorem ptR_src (e : Link ℤ) : ptR e.1 = midpt e - hv e.2 := by
  funext a
  simp [midpt, hv, ptR]

theorem ptR_tgt (e : Link ℤ) : ptR e.tgt = midpt e + hv e.2 := by
  funext a
  simp only [ptR, Link.tgt, unit, Pi.add_apply, Int.cast_add, midpt, hv, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs
  · ring
  · norm_num

theorem theta_midpt (e : Link ℤ) : YMFlow.Lib.Taylor.theta e = if e.2 = 1 then midpt e 0 / 2 else 0 := by
  rw [YMFlow.Lib.Critical.theta_eq]
  split_ifs with h
  · rw [YMFlow.Lib.Critical.midpt_apply, if_neg (by rw [h]; decide), add_zero]
  · rfl

theorem flux_tgt (e e' : Link ℤ) :
    YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (YMFlow.Lib.Taylor.theta e + YMFlow.Lib.Misc.kU (ptR e.tgt) (midpt e')) = ell e.2 (midpt e - midpt e') / 4 := by
  rw [ptR_tgt, theta_midpt]
  unfold YMFlow.Lib.Misc.kU ell hv
  rcases e with ⟨y, i⟩
  fin_cases i <;> simp <;> ring

theorem flux_src (e e' : Link ℤ) :
    YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (-YMFlow.Lib.Taylor.theta e + YMFlow.Lib.Misc.kU (ptR e.1) (midpt e')) = -(ell e.2 (midpt e - midpt e') / 4) := by
  rw [ptR_src, theta_midpt]
  unfold YMFlow.Lib.Misc.kU ell hv
  rcases e with ⟨y, i⟩
  fin_cases i <;> simp <;> ring

theorem Ga_eq (χ : ℝ → ℝ) (X : Lie N) (R t : ℝ) (e e' : Link ℤ) :
    Ga χ X R t e e' =
      (chiR χ R (ptR e.tgt - midpt e') - chiR χ R (midpt e - midpt e')) •
          YMFlow.Lib.Critical.EP X (YMFlow.Lib.Taylor.theta e + YMFlow.Lib.Misc.kU (ptR e.tgt) (midpt e')) (YMFlow.Lib.Critical.m1 e'.2 (ptR e.tgt - midpt e'))
            (YMFlow.Lib.Critical.m2 e'.2 (ptR e.tgt - midpt e')) t -
        (chiR χ R (ptR e.1 - midpt e') - chiR χ R (midpt e - midpt e')) •
          YMFlow.Lib.Critical.EP X (-YMFlow.Lib.Taylor.theta e + YMFlow.Lib.Misc.kU (ptR e.1) (midpt e')) (YMFlow.Lib.Critical.m1 e'.2 (ptR e.1 - midpt e'))
            (YMFlow.Lib.Critical.m2 e'.2 (ptR e.1 - midpt e')) t := by
  unfold Ga
  rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e).symm, YMFlow.Lib.Critical.Dm_src, YMFlow.Lib.Critical.Dm_tgt, YMFlow.Lib.Critical.Mt_eq, YMFlow.Lib.Critical.Mt_eq, neg_mul, YMFlow.Lib.Critical.Ex_mul_EP, YMFlow.Lib.Critical.Ex_mul_EP,
    smul_neg, add_comm, ← sub_eq_add_neg]

theorem tcM_comb2 (X : Lie N) (c₁ c₂ r₁ p₁ q₁ r₂ p₂ q₂ : ℝ) {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM j (fun t => c₂ • YMFlow.Lib.Critical.EP X r₂ p₂ q₂ t - c₁ • YMFlow.Lib.Critical.EP X r₁ p₁ q₁ t) =
      (c₂ * YMFlow.Lib.Critical.ec r₂ p₂ q₂ j - c₁ * YMFlow.Lib.Critical.ec r₁ p₁ q₁ j) • adMat X ^ j := by
  rw [YMFlow.Lib.Taylor.tcM_sub' (YMFlow.Lib.Taylor.SmoothM.smul contDiff_const (YMFlow.Lib.Critical.smoothM_EP X _ _ _))
    (YMFlow.Lib.Taylor.SmoothM.smul contDiff_const (YMFlow.Lib.Critical.smoothM_EP X _ _ _)) hj, YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Critical.smoothM_EP X _ _ _) hj,
    YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Critical.smoothM_EP X _ _ _) hj, YMFlow.Lib.Critical.tcM_EP' X _ _ _ hj, YMFlow.Lib.Critical.tcM_EP' X _ _ _ hj, smul_smul, smul_smul,
    ← sub_smul]

theorem Ak_smul (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (n : Fin 3) (e e' : Link ℤ) :
    ∃ a : ℝ, Ak χ X R n e e' = a • adMat X ^ (n : ℕ) := by
  rw [Ak_tcM, show (fun t => Ga χ X R t e e') = fun t => _ from funext fun t => Ga_eq χ X R t e e',
    tcM_comb2 X _ _ _ _ _ _ _ _ (by omega)]
  exact ⟨_, rfl⟩

/-- **`[t^j]` of the frame of `𝔄`.** -/
theorem Ak_frame (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) {j : ℕ} (hj : j ≤ 2) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (Ak χ X R).frame X linkSites linkSites t e e' α β) =
      Sg χ R j e.2 e'.2 (midpt e - midpt e') * (adMat X ^ j) α β := by
  rw [YMFlow.Lib.Taylor.tc_frame X _ _ e e' (fun n => Ak_tcM χ X R n e e') (smoothM_Ga χ X R e e') hj]
  have hU : ∀ t, Upsilon X t (midpt e') (midpt e) * Ga χ X R t e e' =
      (chiR χ R (midpt e - midpt e' + hv e.2) - chiR χ R (midpt e - midpt e')) •
          YMFlow.Lib.Critical.EP X (ell e.2 (midpt e - midpt e') / 4) (YMFlow.Lib.Critical.m1 e'.2 (midpt e - midpt e' + hv e.2))
            (YMFlow.Lib.Critical.m2 e'.2 (midpt e - midpt e' + hv e.2)) t -
        (chiR χ R (midpt e - midpt e' - hv e.2) - chiR χ R (midpt e - midpt e')) •
          YMFlow.Lib.Critical.EP X (-(ell e.2 (midpt e - midpt e') / 4)) (YMFlow.Lib.Critical.m1 e'.2 (midpt e - midpt e' - hv e.2))
            (YMFlow.Lib.Critical.m2 e'.2 (midpt e - midpt e' - hv e.2)) t := by
    intro t
    rw [Ga_eq, YMFlow.Lib.Critical.Upsilon_rh, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, YMFlow.Lib.Critical.Ex_mul_EP, YMFlow.Lib.Critical.Ex_mul_EP, flux_tgt,
      flux_src, ptR_tgt, ptR_src, add_sub_right_comm, sub_right_comm]
  rw [show (fun t => Upsilon X t (midpt e') (midpt e) * Ga χ X R t e e') = fun t => _ from funext hU,
    tcM_comb2 X _ _ _ _ _ _ _ _ hj]
  rfl

/-! ## The adjoint -/

theorem adMat_pow_transpose (X : Lie N) (j : ℕ) : (adMat X ^ j).transpose = (-1 : ℝ) ^ j • adMat X ^ j := by
  rw [Matrix.transpose_pow, YMFlow.Lib.SUChart.adMat_transpose, show -adMat X = (-1 : ℝ) • adMat X by rw [neg_one_smul], smul_pow]

theorem adMat_pow_swap (X : Lie N) (j : ℕ) (α β : LieIdx N) :
    (adMat X ^ j) β α = (-1 : ℝ) ^ j * (adMat X ^ j) α β := by
  have h := congrFun (congrFun (adMat_pow_transpose X j) α) β
  simpa using h

theorem Ak_adj_frame (χ : ℝ → ℝ) (X : Lie N) (R t : ℝ) (e e' : Link ℤ) (α β : LieIdx N) :
    (Ak χ X R).adj.frame X linkSites linkSites t e e' α β =
      (Ak χ X R).frame X linkSites linkSites t e' e β α := by
  choose a ha using fun n => Ak_smul χ X R n e' e
  have hc : Commute (Upsilon X t (midpt e') (midpt e)) ((Ak χ X R).eval t e' e).transpose := by
    rw [TKer.eval, Matrix.transpose_sum, YMFlow.Lib.SUChart.Upsilon_eq_Ex]
    refine Commute.sum_right _ _ _ fun n _ => ?_
    rw [Matrix.transpose_smul, ha, Matrix.transpose_smul, adMat_pow_transpose]
    exact (((YMFlow.Lib.SUChart.commute_adMat_Ex X _).symm.pow_right _).smul_right _ |>.smul_right _).smul_right _
  show (Upsilon X t (midpt e') (midpt e) * (Ak χ X R).adj.eval t e e') α β =
    (Upsilon X t (midpt e) (midpt e') * (Ak χ X R).eval t e' e) β α
  rw [Lib.Resolvent.eval_adj, hc.eq, ← YMFlow.Lib.Misc.Upsilon_transpose X t (midpt e) (midpt e'), ← Matrix.transpose_mul]
  rfl

/-- **`[t^j]` of the frame of `𝒢^χ`.** -/
theorem Gchi_frame (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) {j : ℕ} (hj : j ≤ 2) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (GchiKer χ X R).frame X linkSites linkSites t e e' α β) =
      (Sg χ R j e.2 e'.2 (midpt e - midpt e') + (-1) ^ j * Sg χ R j e'.2 e.2 (-(midpt e - midpt e'))) *
        (adMat X ^ j) α β := by
  have h : ∀ t, (GchiKer χ X R).frame X linkSites linkSites t e e' α β =
      (Ak χ X R).frame X linkSites linkSites t e e' α β + (Ak χ X R).frame X linkSites linkSites t e' e β α := by
    intro t
    rw [← Ak_adj_frame χ X R t e e' α β, GchiKer_eq]
    show (Upsilon X t (midpt e') (midpt e) * (Ak χ X R + (Ak χ X R).adj).eval t e e') α β = _
    rw [Lib.Resolvent.eval_add, Matrix.mul_add]
    rfl
  rw [show (fun t => (GchiKer χ X R).frame X linkSites linkSites t e e' α β) = _ from funext h,
    YMFlow.Lib.Torus.taylorCoeff_fun_add ((Lib.Taylor.smoothM_frame X _ _ _ e e').at hj α β) ((Lib.Taylor.smoothM_frame X _ _ _ e' e).at hj β α),
    Ak_frame χ X R hj, Ak_frame χ X R hj, adMat_pow_swap X j α β, neg_sub]
  ring

/-! ## The continuum line `G̊^χ` -/

theorem esq_eq_zero {z : Dir → ℝ} (h : esq z = 0) : z = 0 := by
  unfold esq at h
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).1 h k (Finset.mem_univ k)
  exact pow_eq_zero_iff (by norm_num) |>.1 this

theorem GchiCirc_eq (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (i i' : Dir) (z : Dir → ℝ) :
    GchiCirc χ X t R i i' z = YMFlow.Lib.Critical.Pf X (YMFlow.Lib.Laplace.kap * (chiBr χ R 1 z / esq z) * (z i * perpV z i' - perpV z i * z i'))
      (-(YMFlow.Lib.Laplace.kap * (chiBr χ R 1 z / esq z) * (esq z * z i * z i' / 12))) t := by
  have hz : zfrak X t * zfrak X t = (t ^ 2) • adMat X ^ 2 := by
    simp only [zfrak, smul_mul_smul_comm, pow_two]
  rw [GchiCirc, hz]
  simp only [YMFlow.Lib.Critical.Pf, zfrak, YMFlow.Lib.Laplace.kap]
  module

theorem chiBr_one (χ : ℝ → ℝ) (R : ℝ) {z : Dir → ℝ} (hz : z ≠ 0) (hR : R ≠ 0) :
    chiBr χ R 1 z / esq z = deriv χ (esq z / R ^ 2) / R ^ 2 := by
  have h : esq z ≠ 0 := fun h => hz (esq_eq_zero h)
  rw [chiBr, pow_one, iteratedDeriv_one]
  field_simp

theorem tc_Gcirc (χ : ℝ → ℝ) (X : Lie N) {R : ℝ} (hR : R ≠ 0) {j : ℕ} (hj : j ≤ 2) (i i' : Dir) (z : Dir → ℝ)
    (α β : LieIdx N) :
    taylorCoeff j (fun t => extZero (GchiCirc χ X t R i i') z α β) = gG χ R j i i' z * (adMat X ^ j) α β := by
  by_cases hz : z = 0
  · subst hz
    simp only [extZero, if_true, Matrix.zero_apply]
    rw [YMFlow.Lib.Misc.tc_const]
    have h0 : gG χ R j i i' 0 = 0 := by
      simp only [gG, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
      unfold YMFlow.Lib.Critical.ec; split_ifs <;> ring
    rw [h0, zero_mul]
    split_ifs <;> rfl
  · simp only [extZero, if_neg hz]
    have h := congrFun (congrFun (YMFlow.Lib.Critical.tcM_Pf X (YMFlow.Lib.Laplace.kap * (chiBr χ R 1 z / esq z) * (z i * perpV z i' - perpV z i * z i'))
      (-(YMFlow.Lib.Laplace.kap * (chiBr χ R 1 z / esq z) * (esq z * z i * z i' / 12))) hj) α) β
    simp only [YMFlow.Lib.Taylor.tcM, Matrix.smul_apply, smul_eq_mul] at h
    simp only [GchiCirc_eq]
    rw [h, gG, chiBr_one χ R hz hR]

/-! ## The equality clause for `𝒢^χ` -/

theorem Gchi_coef (χ : ℝ → ℝ) (X : Lie N) {R : ℝ} (hR : R ≠ 0) {j : ℕ} (hj : j ≤ 2) (e e' : Link ℤ)
    (α β : LieIdx N) :
    taylorCoeff j (fun t => ((GchiKer χ X R).frame X linkSites linkSites t e e' -
        extZero (GchiCirc χ X t R e.2 e'.2) (midpt e - midpt e')) α β) =
      (Sg χ R j e.2 e'.2 (midpt e - midpt e') + (-1) ^ j * Sg χ R j e'.2 e.2 (-(midpt e - midpt e')) -
        gG χ R j e.2 e'.2 (midpt e - midpt e')) * (adMat X ^ j) α β := by
  have hs : YMFlow.Lib.Taylor.SmoothM fun t => extZero (GchiCirc χ X t R e.2 e'.2) (midpt e - midpt e') := by
    by_cases hz : midpt e - midpt e' = 0
    · simp only [extZero, if_pos hz]; exact YMFlow.Lib.Taylor.SmoothM.const 0
    · simp only [extZero, if_neg hz, GchiCirc_eq]; exact YMFlow.Lib.Critical.smoothM_Pf X _ _
  simp only [Matrix.sub_apply]
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField ((Lib.Taylor.smoothM_frame X _ _ _ e e').at hj α β) (hs.at hj α β), Gchi_frame χ X R hj,
    tc_Gcirc χ X hR hj, sub_mul]

/-! ## The support of `𝔄` -/

theorem esq_add_hv (z : Dir → ℝ) (i : Dir) (s : ℝ) : esq (z + s • hv i) = esq z + s * z i + s ^ 2 / 4 := by
  unfold esq hv
  have h : ∀ k, ((z + s • (1 / 2 : ℝ) • Pi.single i (1 : ℝ) : Dir → ℝ)) k ^ 2 =
      z k ^ 2 + (if k = i then s * z i + s ^ 2 / 4 else 0) := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk; ring
    · ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- `χ_R(z ± h) = χ_R(z)` near and far. -/
theorem chiR_hv (χ : ℝ → ℝ) (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {z : Dir → ℝ}
    (hz : enorm4 z ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 z) (i : Dir) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    chiR χ R (z + s • hv i) = chiR χ R z := by
  have hR0 : 0 < R ^ 2 := by positivity
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsz : |s * z i| ≤ enorm4 z := by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp [Lib.Misc.abs_le_enorm4]
  have h0 : 0 ≤ enorm4 z := Real.sqrt_nonneg _
  have hA0 : 0 ≤ esq (z + s • hv i) := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hB0 : 0 ≤ esq z := Finset.sum_nonneg fun k _ => sq_nonneg _
  unfold chiR
  have hA : esq (z + s • hv i) = enorm4 z ^ 2 + s * z i + 1 / 4 := by
    rw [esq_add_hv, hs2, Lib.Misc.esq_eq_sq]
  have hB := Lib.Misc.esq_eq_sq z
  have hab := abs_le.1 hsz
  rcases hz with hz | hz
  · rw [hχ.2.2.1 _ (div_nonneg hA0 hR0.le) ((div_le_one hR0).2 (by rw [hA]; nlinarith)),
      hχ.2.2.1 _ (div_nonneg hB0 hR0.le) ((div_le_one hR0).2 (by rw [hB]; nlinarith))]
  · rw [hχ.2.2.2 _ ((le_div_iff₀ hR0).2 (by rw [hA]; nlinarith)),
      hχ.2.2.2 _ ((le_div_iff₀ hR0).2 (by rw [hB]; nlinarith))]

theorem Ak_zero (χ : ℝ → ℝ) (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 2 ≤ R) (n : Fin 3) (e e' : Link ℤ)
    (hz : enorm4 (midpt e - midpt e') ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt e')) :
    Ak χ X R n e e' = 0 := by
  have h1 := chiR_hv χ hχ hR hz e.2 (s := 1) (Or.inl rfl)
  have h2 := chiR_hv χ hχ hR hz e.2 (s := -1) (Or.inr rfl)
  rw [one_smul] at h1
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  rw [Ak_tcM, show (fun t => Ga χ X R t e e') = fun _ => 0 from funext fun t => by
    rw [Ga_eq, ptR_tgt, ptR_src, add_sub_right_comm, sub_right_comm, h1, h2, sub_self, zero_smul, zero_sub, neg_eq_zero, zero_smul]]
  exact YMFlow.Lib.Taylor.tcM_zero_fun _

end YMFlow.M3.Proofs.Insert
