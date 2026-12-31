module

public import YMFlow.M3.Proofs.PolyGen.Dd
public import YMFlow.Lib.Series.Series08
public import YMFlow.Lib.Ward.RL1

/-!
# l.polygen, helper: the part `ℳ̇·𝒫𝒫` of `ℳ̇𝒦`

With `Y = x - m''`, `d = m'' - m_e`: `ℳ̇¹(x,e) = m₁(e₂, Y + d)A`, `ℳ̇²(x,e) = (ρ(x,m_e)m₁ + m₂)A²`,
`𝒫𝒫⁰(e,e'') = c⁰ᵀ`, `𝒫𝒫¹(e,e'') = c⁰ᵀρ(m_e,m'')A + c¹ᵀ` (`cʲ = [tʲ]Φ(e'',e)`). The weights are sums of products
of affine functions of `d`, so the moments of x.spin give `Σ_e ℳ̇𝒫𝒫` as a multiple of `Aⁿ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.PolyGen

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Affine pieces -/

/-- The vector `s e_k`. -/
def sev (s : ℝ) (k : Dir) : Dir → ℝ := fun a => if a = k then s else 0

theorem af_sev (c0 s : ℝ) (k : Dir) (d : Dir → ℝ) : Lib.Series.af c0 (sev s k) d = c0 + s * d k := by
  simp [Lib.Series.af, sev]

theorem af_zero (c0 : ℝ) (d : Dir → ℝ) : Lib.Series.af c0 0 d = c0 := by simp [Lib.Series.af]

/-- The linear part of `m₁(i',·)`. -/
def vp (i' : Dir) : Dir → ℝ := fun k => Lib.Laplace.kap / 2 * perpV (sev 1 k) i'

theorem m1_af (i' : Dir) (Y d : Dir → ℝ) : Lib.Critical.m1 i' (Y + d) = Lib.Series.af (Lib.Critical.m1 i' Y) (vp i') d := by
  fin_cases i' <;> simp [Lib.Critical.m1, Lib.Series.af, vp, sev, Lib.Critical.perpV_apply] <;> ring

/-! ## The weights -/

/-- `m₁(i', Y + d)`. -/
def gp (x : Pt ℤ) (e'' : Link ℤ) (i' : Dir) (d : Dir → ℝ) : ℝ := Lib.Critical.m1 i' (ptR x - midpt e'' + d)

/-- `m₁(i', Y + d)ρ(m'' - d, m'')`. -/
def gpr (x : Pt ℤ) (e'' : Link ℤ) (i' : Dir) (d : Dir → ℝ) : ℝ :=
  gp x e'' i' d * Lib.Misc.kU (midpt e'' - d) (midpt e'')

/-- `ρ(x, m'' - d)m₁(i', Y + d) + m₂(i', Y + d)`. -/
def gq (x : Pt ℤ) (e'' : Link ℤ) (i' : Dir) (d : Dir → ℝ) : ℝ :=
  Lib.Misc.kU (ptR x) (midpt e'' - d) * gp x e'' i' d + Lib.Critical.m2 i' (ptR x - midpt e'' + d)

/-- The moment of `gpr`. -/
def tpr (x : Pt ℤ) (e'' : Link ℤ) (i' : Dir) : ℝ :=
  Lib.Critical.m1 i' (ptR x - midpt e'') * Lib.Misc.dot (sev (-1 / 2) 0) (sev 1 1) + midpt e'' 0 * Lib.Misc.dot (vp i') (sev 1 1) +
    0 * Lib.Misc.dot (vp i') (sev (-1 / 2) 0)

/-- The moment of `gq`. -/
def tq (x : Pt ℤ) (e'' : Link ℤ) (i' : Dir) : ℝ :=
  ((ptR x 0 + midpt e'' 0) / 2 * Lib.Misc.dot (sev (-1) 1) (vp i') +
      (midpt e'' 1 - ptR x 1) * Lib.Misc.dot (sev (-1 / 2) 0) (vp i') +
      Lib.Critical.m1 i' (ptR x - midpt e'') * Lib.Misc.dot (sev (-1 / 2) 0) (sev (-1) 1)) +
    ∑ k, -Lib.Laplace.kap / 48 * ((ptR x - midpt e'') k * Lib.Misc.dot (sev 1 k) (sev 1 i') +
      (ptR x - midpt e'') k * Lib.Misc.dot (sev 1 k) (sev 1 i') + (ptR x - midpt e'') i' * Lib.Misc.dot (sev 1 k) (sev 1 k)) +
    Lib.Laplace.kap / 192 * ((ptR x - midpt e'') i' * Lib.Misc.dot 0 0 + 1 * Lib.Misc.dot (sev 1 i') 0 + 1 * Lib.Misc.dot (sev 1 i') 0)

variable {W : LocalTerms N c Cj} {X : Lie N}

theorem Mom0.zero (f : Link ℤ) : Lib.Series.Mom0 W X f (fun _ _ => 0) (fun _ => 0) := by
  intro i' β γ
  simp

theorem Mom0.sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : Link ℤ} {g : ι → Dir → (Dir → ℝ) → ℝ}
    {τ : ι → Dir → ℝ} (h : ∀ k ∈ s, Lib.Series.Mom0 W X f (g k) (τ k)) :
    Lib.Series.Mom0 W X f (fun i' d => ∑ k ∈ s, g k i' d) (fun i' => ∑ k ∈ s, τ k i') := by
  induction s using Finset.induction_on with
  | empty => simpa using Mom0.zero (W := W) (X := X) f
  | insert k s hk ih =>
    have h1 := h k (Finset.mem_insert_self k s)
    have h2 := ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk')
    exact (h1.add h2).congr (fun i' d => by rw [Finset.sum_insert hk]) (fun i' => by rw [Finset.sum_insert hk])

theorem mom_gp (hX : ‖X‖ ≤ 1) {x : Pt ℤ} {e'' : Link ℤ} (H : Lib.Series.MomH0 W X e'') :
    Lib.Series.Mom0 W X e'' (gp x e'') (fun _ => 0) :=
  (Lib.Series.mom0_af3 hX H (fun i' => Lib.Critical.m1 i' (ptR x - midpt e'')) (fun _ => 1) (fun _ => 1) vp (fun _ => 0)
    (fun _ => 0)).congr (fun i' d => by simp only [af_zero, mul_one, gp, m1_af]) (fun i' => by simp [Lib.Misc.dot])

theorem mom_gpr (hX : ‖X‖ ≤ 1) {x : Pt ℤ} {e'' : Link ℤ} (H : Lib.Series.MomH0 W X e'') :
    Lib.Series.Mom0 W X e'' (gpr x e'') (tpr x e'') :=
  (Lib.Series.mom0_af3 hX H (fun i' => Lib.Critical.m1 i' (ptR x - midpt e'')) (fun _ => midpt e'' 0) (fun _ => 0) vp
    (fun _ => sev (-1 / 2) 0) (fun _ => sev 1 1)).congr (fun i' d => by
      simp only [gpr, gp, m1_af, af_sev, Lib.Misc.kU, Pi.sub_apply]
      ring) (fun i' => rfl)

theorem mom_gq (hX : ‖X‖ ≤ 1) {x : Pt ℤ} {e'' : Link ℤ} (H : Lib.Series.MomH0 W X e'') :
    Lib.Series.Mom0 W X e'' (gq x e'') (tq x e'') := by
  have hC := Lib.Series.mom0_af3 hX H (fun _ => (ptR x 0 + midpt e'' 0) / 2) (fun _ => midpt e'' 1 - ptR x 1)
    (fun i' => Lib.Critical.m1 i' (ptR x - midpt e'')) (fun _ => sev (-1 / 2) 0) (fun _ => sev (-1) 1) vp
  have hK := Mom0.sum (W := W) (X := X) (f := e'') Finset.univ fun k _ =>
    (Lib.Series.mom0_af3 hX H (fun _ => (ptR x - midpt e'') k) (fun _ => (ptR x - midpt e'') k)
      (fun i' => (ptR x - midpt e'') i') (fun _ => sev 1 k) (fun _ => sev 1 k) (fun i' => sev 1 i')).smul
      (-Lib.Laplace.kap / 48)
  have hL := (Lib.Series.mom0_af3 hX H (fun i' => (ptR x - midpt e'') i') (fun _ => 1) (fun _ => 1) (fun i' => sev 1 i')
    (fun _ => 0) (fun _ => 0)).smul (Lib.Laplace.kap / 192)
  refine ((hC.add hK).add hL).congr (fun i' d => ?_) (fun i' => rfl)
  simp only [gq, gp, m1_af, af_sev, af_zero, Lib.Misc.kU, Lib.Critical.m2, esq, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply]
  ring

/-! ## The coefficients -/

theorem dv_add (x : Pt ℤ) (e'' e : Link ℤ) : ptR x - midpt e = ptR x - midpt e'' + Lib.Misc.dv e'' e := by
  simp [Lib.Misc.dv]

theorem midpt_dv (e'' e : Link ℤ) : midpt e = midpt e'' - Lib.Misc.dv e'' e := by
  simp [Lib.Misc.dv]

theorem MdotKer_zero' (X : Lie N) (x : Pt ℤ) (e : Link ℤ) : MdotKer X 0 x e = 0 := by
  rw [Lib.Critical.MdotKer_eq]
  simp [Lib.Critical.ec]

theorem MdotKer_one' (X : Lie N) (x : Pt ℤ) (e'' e : Link ℤ) :
    MdotKer X 1 x e = gp x e'' e.2 (Lib.Misc.dv e'' e) • adMat X := by
  rw [Lib.Critical.MdotKer_eq, dv_add x e'' e]
  simp [Lib.Critical.ec, gp]

theorem MdotKer_two' (X : Lie N) (x : Pt ℤ) (e'' e : Link ℤ) :
    MdotKer X 2 x e = gq x e'' e.2 (Lib.Misc.dv e'' e) • adMat X ^ 2 := by
  rw [Lib.Critical.MdotKer_eq, dv_add x e'' e]
  conv_lhs => rw [midpt_dv e'' e]
  simp [Lib.Critical.ec, gq, gp]

theorem PPk_zero (W : LocalTerms N c Cj) (hX : ‖X‖ ≤ 1) (e e'' : Link ℤ) :
    Lib.Critical.PPk W X 0 e e'' = (Lib.Series.cfM W X 0 e'' e).transpose := by
  show Lib.Taylor.tcM 0 (fun t => (Lib.Taylor.Phi W X t e'' e).transpose * Lib.SUChart.Ex X (Lib.Misc.kU (midpt e) (midpt e'') * t)) = _
  rw [Lib.Taylor.tcM_mul (Lib.Critical.smoothM_Phi W hX e'' e).transpose (Lib.Taylor.smoothM_Ex X _) (by norm_num)]
  simp [Lib.Taylor.tcM_transpose, Lib.Taylor.tcM_Ex, Lib.Series.cfM]

theorem PPk_one (W : LocalTerms N c Cj) (hX : ‖X‖ ≤ 1) (e e'' : Link ℤ) :
    Lib.Critical.PPk W X 1 e e'' = (Lib.Series.cfM W X 0 e'' e).transpose * (Lib.Misc.kU (midpt e) (midpt e'') • adMat X) +
      (Lib.Series.cfM W X 1 e'' e).transpose := by
  show Lib.Taylor.tcM 1 (fun t => (Lib.Taylor.Phi W X t e'' e).transpose * Lib.SUChart.Ex X (Lib.Misc.kU (midpt e) (midpt e'') * t)) = _
  rw [Lib.Taylor.tcM_mul (Lib.Critical.smoothM_Phi W hX e'' e).transpose (Lib.Taylor.smoothM_Ex X _) (by norm_num)]
  simp [Finset.sum_range_succ, Lib.Taylor.tcM_transpose, Lib.Taylor.tcM_Ex, Lib.Series.cfM]

/-! ## Sums -/

theorem tsum_AT {F : Link ℤ → LieEnd N} (hF : Summable F) (A B : LieEnd N) :
    ∑' e, A * (F e).transpose * B = A * (∑' e, F e).transpose * B := by
  rw [((hF.matrix_transpose).mul_left A).tsum_mul_right B, hF.matrix_transpose.tsum_mul_left A,
    ← Matrix.transpose_tsum]

theorem summable_AT {F : Link ℤ → LieEnd N} (hF : Summable F) (A B : LieEnd N) :
    Summable fun e => A * (F e).transpose * B :=
  (hF.matrix_transpose.mul_left A).mul_right B

theorem mul_two_eq {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s'' : S'') :
    F.mul G 2 s s'' = ∑' s', F 0 s s' * G 2 s' s'' + ∑' s', F 1 s s' * G 1 s' s'' +
      ∑' s', F 2 s s' * G 0 s' s'' := by
  simp [TKer.mul, Fin.sum_univ_three]

theorem mul_one_eq {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s'' : S'') :
    F.mul G 1 s s'' = ∑' s', F 0 s s' * G 1 s' s'' + ∑' s', F 1 s s' * G 0 s' s'' := by
  simp [TKer.mul, Fin.sum_univ_three]

/-- The coefficient of `A²` in `ℳ̇𝒫𝒫`. -/
def psc (x : Pt ℤ) (e'' : Link ℤ) : ℝ :=
  -2 * tpr x e'' e''.2 - 2 * tq x e'' e''.2 -
    ∑ i', Lib.Critical.m1 i' (ptR x - midpt e'') * (-2 * OmegaM e''.2 i')

theorem MP_zero (W : LocalTerms N c Cj) (X : Lie N) (x : Pt ℤ) (e'' : Link ℤ) :
    (MdotKer X).mul (Lib.Critical.PPk W X) 0 x e'' = 0 := by
  rw [Lib.Ward.mul_zero_apply]
  simp [MdotKer_zero']

theorem MP_one (hX : ‖X‖ ≤ 1) (x : Pt ℤ) (e'' : Link ℤ) (H : Lib.Series.MomH0 W X e'') :
    (MdotKer X).mul (Lib.Critical.PPk W X) 1 x e'' = 0 := by
  rw [mul_one_eq]
  simp only [MdotKer_zero', Matrix.zero_mul, tsum_zero, zero_add]
  obtain ⟨hs, ht⟩ := (mom_gp hX (x := x) H).tsum
  have hpt : ∀ e, MdotKer X 1 x e * Lib.Critical.PPk W X 0 e e'' =
      adMat X * (gp x e'' e.2 (Lib.Misc.dv e'' e) • Lib.Series.cfM W X 0 e'' e).transpose * 1 := by
    intro e
    rw [MdotKer_one' X x e'' e, PPk_zero W hX, Matrix.transpose_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
  simp only [hpt]
  rw [tsum_AT (Lib.Series.summableM hs), ht]
  simp

theorem MP_two (hX : ‖X‖ ≤ 1) (x : Pt ℤ) (e'' : Link ℤ) (H0 : Lib.Series.MomH0 W X e'') (H1 : Lib.Series.MomH1 W X e'') :
    (MdotKer X).mul (Lib.Critical.PPk W X) 2 x e'' = psc x e'' • adMat X ^ 2 := by
  rw [mul_two_eq]
  simp only [MdotKer_zero', Matrix.zero_mul, tsum_zero, zero_add]
  obtain ⟨hs1, ht1⟩ := (mom_gpr hX (x := x) H0).tsum
  obtain ⟨hs2, ht2⟩ := Lib.Series.mom1_tsum hX H1 (fun i' => Lib.Critical.m1 i' (ptR x - midpt e'')) vp
  obtain ⟨hs3, ht3⟩ := (mom_gq hX (x := x) H0).tsum
  have hp11 : ∀ e, MdotKer X 1 x e * Lib.Critical.PPk W X 1 e e'' =
      adMat X * (gpr x e'' e.2 (Lib.Misc.dv e'' e) • Lib.Series.cfM W X 0 e'' e).transpose * adMat X +
      adMat X * (Lib.Series.af (Lib.Critical.m1 e.2 (ptR x - midpt e'')) (vp e.2) (Lib.Misc.dv e'' e) • Lib.Series.cfM W X 1 e'' e).transpose * 1 := by
    intro e
    rw [MdotKer_one' X x e'' e, PPk_one W hX, midpt_dv e'' e, gpr, ← m1_af]
    simp only [gp, Matrix.transpose_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
      smul_smul, Matrix.mul_assoc]
    rw [mul_comm]
  have hp20 : ∀ e, MdotKer X 2 x e * Lib.Critical.PPk W X 0 e e'' =
      adMat X ^ 2 * (gq x e'' e.2 (Lib.Misc.dv e'' e) • Lib.Series.cfM W X 0 e'' e).transpose * 1 := by
    intro e
    rw [MdotKer_two' X x e'' e, PPk_zero W hX, Matrix.transpose_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
  simp only [hp11, hp20]
  rw [(summable_AT (Lib.Series.summableM hs1) _ _).tsum_add (summable_AT (Lib.Series.summableM hs2) _ _),
    tsum_AT (Lib.Series.summableM hs1), tsum_AT (Lib.Series.summableM hs2), tsum_AT (Lib.Series.summableM hs3), ht1, ht2, ht3]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Lib.SUChart.adMat_transpose, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_neg, psc, pow_two]
  module

end YMFlow.M3.Proofs.PolyGen
