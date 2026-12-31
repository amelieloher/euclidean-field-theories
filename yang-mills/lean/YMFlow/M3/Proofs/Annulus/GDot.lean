module

public import YMFlow.M3.Proofs.Annulus.GVar3
public import YMFlow.Lib.Ward.PH1

/-!
# l.annulus, helper: the line `𝒩̇` (B:766, B:952-955)

`Ndc = D^{(2)}𝒮̇` is the continuum line of `𝒩̇ = 𝒮̇𝒟*`: by (iii) of `IsFundSol` the coefficients of `𝒮_R` are affine in
`log R` (`mk_aff`), so `𝒩̇ = (𝒩_4 - 𝒩_2)/log 2`, and `N̊_R = N̊_2 + log(R/2)D^{(2)}𝒮̇` (`Ncirc_lin`); the remainders of
`𝒩_4` and `𝒩_2` coincide, so `[tʲ]𝒩̇ = [tʲ]Ndc` at the separations `≥ 1` (`tc_Ndot`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory Filter Topology
open YMFlow.Lib.Ward (T3 tT)
open scoped ContDiff

variable {N : ℕ} {R : ℝ}

/-- The continuum line of `𝒩̇`: `D^{(2)}𝒮̇`. -/
def Ndc (X : Lie N) (t : ℝ) (a : Dir) (x : Dir → ℝ) : LieEnd N := Dop2 X t (Sdot X t) a x

lemma Sdot_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (w : Dir → ℝ) :
    Sdot X t (R • w) = (R ^ 2)⁻¹ • Sdot X (R ^ 2 * t) w := by
  unfold Sdot
  rw [YMFlow.Lib.Misc.qfrak_smul, zz, zz]
  have h2 : R ≠ 0 := hR.ne'
  match_scalars
  field_simp

lemma Ndc_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (a : Dir) {w : Dir → ℝ} (hw : w ≠ 0) :
    Ndc X t a (R • w) = (R ^ 3)⁻¹ • Ndc X (R ^ 2 * t) a w := by
  unfold Ndc Dop2
  rw [posDeriv_scale hR hw (fun v _ => Sdot_scale X t hR v), Sdot_scale X t hR, perpV_smul,
    YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul, smul_sub, smul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
  match_scalars <;> field_simp

lemma sm_Sdot (X : Lie N) (p : P3) : SmE (fun q : P3 => Sdot X q.1 q.2.2) p := by
  unfold Sdot
  exact SmE.smul (cda_y ((cd_qfrak.div_const _).contDiffAt)) ((sm_zfrak X p).mul (sm_zfrak X p))

lemma sm_Ndc (X : Lie N) (a : Dir) {p : P3} (hp : p.2.2 ≠ 0) : SmE (fun q : P3 => Ndc X q.1 a q.2.2) p :=
  sm_Dop2 X (L := fun q => Sdot X q.1 q.2.2) (fun q _ => sm_Sdot X q) a hp

lemma cline_Ndc (X : Lie N) (a : Dir) : CLine 3 (fun t (_ : ℝ) y => Ndc X t a y) :=
  cline_of (fun t _ _ hR hw => Ndc_scale X t hR a hw) fun _ _ _ hp => sm_Ndc X a hp

lemma cline_Ndc_neg (X : Lie N) (a : Dir) : CLine 3 (fun t (_ : ℝ) y => Ndc X t a (-y)) := by
  refine cline_of (fun t R w hR hw => ?_) fun R hR p hp => ?_
  · rw [← smul_neg]; exact Ndc_scale X t hR a (neg_ne_zero.2 hw)
  · have h := sm_Ndc X a (p := (p.1, p.2.1, -p.2.2)) (neg_ne_zero.2 hp)
    exact h.comp (g := fun q : P3 => (q.1, q.2.1, -q.2.2)) (by fun_prop) rfl

/-! ## `N̊_R = N̊_2 + log(R/2)D^{(2)}𝒮̇` -/

lemma Scirc_lin (X : Lie N) (t : ℝ) (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) :
    Scirc X t R x = Scirc X t 2 x + Real.log (R / 2) • Sdot X t x := by
  have he : enorm4 x ≠ 0 := YMFlow.Lib.Misc.enorm4_ne_zero hx
  unfold Scirc Sdot varsig
  rw [Real.log_div he hR.ne', Real.log_div he two_ne_zero, Real.log_div hR.ne' two_ne_zero]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  match_scalars <;> field_simp
  ring

lemma posDeriv_lin {ι κ : Type} {F f g : (Dir → ℝ) → Matrix ι κ ℝ} {c : ℝ} {i : Dir} {x : Dir → ℝ}
    (hf : ∀ a b, DifferentiableAt ℝ (fun s : ℝ => f (x + s • Pi.single i 1) a b) 0)
    (hg : ∀ a b, DifferentiableAt ℝ (fun s : ℝ => g (x + s • Pi.single i 1) a b) 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ),
      F (x + s • Pi.single i 1) = f (x + s • Pi.single i 1) + c • g (x + s • Pi.single i 1)) :
    posDeriv F i x = posDeriv f i x + c • posDeriv g i x := by
  funext a b
  simp only [posDeriv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have he' : (fun s : ℝ => F (x + s • Pi.single i 1) a b) =ᶠ[𝓝 0]
      fun s => f (x + s • Pi.single i 1) a b + c * g (x + s • Pi.single i 1) a b :=
    he.mono fun s hs => by simp only [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he'.deriv_eq]
  exact ((hf a b).hasDerivAt.add ((hg a b).hasDerivAt.const_mul c)).deriv

lemma diff_line {L : P3 → LieEnd N} {t : ℝ} {x : Dir → ℝ} (hL : SmE L (t, 0, x)) (i : Dir) (a b : LieIdx N) :
    DifferentiableAt ℝ (fun s : ℝ => L (t, 0, x + s • Pi.single i 1) a b) 0 := by
  have hp : ((t, 0, x + (0 : ℝ) • Pi.single i 1) : P3) = (t, 0, x) := by simp
  rw [← hp] at hL
  have h := (hL a b).comp (0 : ℝ) (f := fun s : ℝ => ((t, 0, x + s • Pi.single i 1) : P3)) (by fun_prop)
  exact h.differentiableAt (by simp)

lemma Ncirc_lin (X : Lie N) (t : ℝ) (hR : 0 < R) (a : Dir) {x : Dir → ℝ} (hx : x ≠ 0) :
    Ncirc X t R a x = Ncirc X t 2 a x + Real.log (R / 2) • Ndc X t a x := by
  unfold Ncirc Ndc Dop2
  have hc : Continuous (fun s : ℝ => x + s • Pi.single a (1 : ℝ)) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • Pi.single a (1 : ℝ) ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using hx)
  rw [posDeriv_lin (f := Scirc X t 2) (g := Sdot X t) (c := Real.log (R / 2))
      (diff_line (L := fun q : P3 => Scirc X q.1 2 q.2.2) (sm_Scirc X two_ne_zero hx) a)
      (diff_line (L := fun q : P3 => Sdot X q.1 q.2.2) (sm_Sdot X _) a)
      (hev.mono fun s hs => Scirc_lin X t hR hs),
    Scirc_lin X t hR hx]
  simp only [Matrix.mul_add, Matrix.mul_smul]
  module

/-! ## The lattice kernel `𝒩̇` -/

/-- The lattice kernel `𝒮̇`. -/
def SdK (X : Lie N) : TKer N (Pt ℤ) (Pt ℤ) := TKer.ofFrame X ptSites ptSites fun t x x' => Sdot X t (ptR x - ptR x')

lemma cd_Sdot_t (X : Lie N) (y : Dir → ℝ) (α β : LieIdx N) : ContDiff ℝ ∞ (fun t => Sdot X t y α β) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (sm_Sdot X ((t, 0, y) : P3) α β).comp t (f := fun t : ℝ => ((t, 0, y) : P3)) (by fun_prop)

lemma S_aff {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) (n : Fin 3) (x x' : Pt ℤ) :
    S 4 n x x' = S 2 n x x' + Real.log 2 • SdK X n x x' := by
  ext α β
  have := YMFlow.Lib.Ward.mk_aff X ptSites ptSites S (fun t x x' => Sdot X t (ptR x - ptR x'))
    (fun _ _ _ _ => ((cd_Sdot_t X _ _ _).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
    (fun R hR j s s' α β => (hF.2.2 R hR j).2 s s' α β) (by norm_num : (2 : ℝ) ≤ 4) x x' α β
  rw [show (4 : ℝ) / 2 = 2 by norm_num] at this
  exact congrFun this n

lemma mul_end {S : Type} {G : TKer N (Pt ℤ) (Link ℤ)} (hG : EndSupp G) (F : TKer N S (Pt ℤ)) (n : Fin 3) (s : S)
    (e : Link ℤ) : (F.mul G) n s e = ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = n then F a s e.1 * G b e.1 e + F a s e.tgt * G b e.tgt e else 0 := by
  simp only [TKer.mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [tsum_eq_sum (s := {e.1, e.tgt}), Finset.sum_pair (YMFlow.Lib.Misc.tgt_ne e)]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [hG b y e (Ne.symm hy.1) (Ne.symm hy.2), Matrix.mul_zero]
  · rfl

lemma N_aff {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) :
    M3.nOf X (S 4) n x e = M3.nOf X (S 2) n x e + Real.log 2 • M3.NdotKer X n x e := by
  have hN : M3.NdotKer X = (SdK X).mul (Dker0 X).adj := rfl
  unfold M3.nOf
  rw [hN, mul_end (endSupp_adj X), mul_end (endSupp_adj X), mul_end (endSupp_adj X), Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [S_aff hF, S_aff hF]
    simp only [Matrix.add_mul, Matrix.smul_mul, smul_add]
    abel
  · rw [smul_zero, add_zero]

lemma frame_aff {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) (t : ℝ) (x : Pt ℤ) (e : Link ℤ) :
    (M3.nOf X (S 4)).frame X ptSites linkSites t x e =
      (M3.nOf X (S 2)).frame X ptSites linkSites t x e + Real.log 2 • (M3.NdotKer X).frame X ptSites linkSites t x e := by
  unfold TKer.frame TKer.eval
  rw [← Matrix.mul_smul, ← Matrix.mul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [N_aff hF, smul_add, smul_comm]

lemma cd_Ncirc_t (X : Lie N) {R : ℝ} (hR : R ≠ 0) (a : Dir) {y : Dir → ℝ} (hy : y ≠ 0) (α β : LieIdx N) :
    ContDiff ℝ 2 (fun t => Ncirc X t R a y α β) :=
  (contDiff_iff_contDiffAt.2 fun t =>
    (sm_Ncirc X hR a (p := ((t, 0, y) : P3)) hy α β).comp t (f := fun t : ℝ => ((t, 0, y) : P3))
      (by fun_prop)).of_le (WithTop.coe_le_coe.2 le_top)

/-- **`[tʲ]𝒩̇ = [tʲ]D^{(2)}𝒮̇`** at the separations `≥ 1`. -/
lemma tc_Ndot {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) (j : Fin 3) (x : Pt ℤ) (e : Link ℤ) (α β : LieIdx N)
    (h1 : 1 ≤ enorm4 (ptR x - midpt e)) :
    taylorCoeff j (fun t => ((M3.NdotKer X).frame X ptSites linkSites t x e - Ndc X t e.2 (ptR x - midpt e)) α β) =
      0 := by
  set y := ptR x - midpt e
  have hy : y ≠ 0 := ne_zero_of_enorm4 (by linarith)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e1 : (fun t => ((M3.NdotKer X).frame X ptSites linkSites t x e - Ndc X t e.2 y) α β) = fun t =>
      (Real.log 2)⁻¹ * (((M3.nOf X (S 4)).frame X ptSites linkSites t x e - Ncirc X t 4 e.2 y) α β -
        ((M3.nOf X (S 2)).frame X ptSites linkSites t x e - Ncirc X t 2 e.2 y) α β) := by
    funext t
    rw [frame_aff hF, Ncirc_lin X t (by norm_num : (0 : ℝ) < 4) e.2 hy, show (4 : ℝ) / 2 = 2 by norm_num]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have cf : ∀ R : ℝ, R ≠ 0 → ContDiff ℝ 2
      (fun t => ((M3.nOf X (S R)).frame X ptSites linkSites t x e - Ncirc X t R e.2 y) α β) := fun R hR =>
    (YMFlow.Lib.Ward.contDiff_frame X ptSites linkSites (M3.nOf X (S R)) x e α β).sub (cd_Ncirc_t X hR e.2 hy α β)
  rw [e1, YMFlow.Lib.Taylor.taylorCoeff_const_mul,
    YMFlow.Lib.Taylor.taylorCoeff_sub (cf 4 (by norm_num)) (cf 2 (by norm_num)) (by omega)]
  obtain ⟨FG, FS, FN, -, -, -, hA⟩ := hF.2.1 j
  have h4 : (taylorCoeff j fun t => ((M3.nOf X (S 4)).frame X ptSites linkSites t x e - Ncirc X t 4 e.2 y) α β) =
      FN e.2 α β y := (hA 4 (by norm_num)).2.2 x e α β h1
  have h2 : (taylorCoeff j fun t => ((M3.nOf X (S 2)).frame X ptSites linkSites t x e - Ncirc X t 2 e.2 y) α β) =
      FN e.2 α β y := (hA 2 le_rfl).2.2 x e α β h1
  rw [h4, h2, sub_self, mul_zero]

lemma commute_Sdot (X : Lie N) (t : ℝ) (y : Dir → ℝ) : Commute (Sdot X t y) (adMat X) := by
  have hz : Commute (zfrak X t) (adMat X) := ((Commute.refl (adMat X)).smul_left t)
  exact (hz.mul_left hz).smul_left _

lemma commColourX_NdotKer (X : Lie N) : (M3.NdotKer X).CommColourX X :=
  commColourX_mul_gen (YMFlow.Lib.Torus.commColourX_ofFrame _ _
    (fun _ _ a c => (cd_Sdot_t X _ a c).of_le (WithTop.coe_le_coe.2 le_top))
    (fun t x x' => commute_Sdot X t (ptR x - ptR x'))) (commColourX_adj X)

end YMFlow.M3.Proofs.Annulus
