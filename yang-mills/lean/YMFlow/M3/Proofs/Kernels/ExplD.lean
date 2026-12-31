module

public import YMFlow.M3.Proofs.Kernels.ExplG

/-!
# l.kernels, helper: derivatives of the kernel of the continuum

`Δ` and the gradient of the scalars of `EX`, on `Uo`: `Δ(Pς)` for quadratic `P`, and the two identities of the decay
argument.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {d : Dir → ℝ}

/-- The Laplacian. -/
def lap (U : (Dir → ℝ) → ℂ) (d : Dir → ℝ) : ℂ := ∑ b, pd b (pd b U) d

lemma ne_zero_of_Uo (hd : d ∈ Uo) : d ≠ 0 := fun h => by
  have := pos_of_Uo hd
  rw [h, norm_zero] at this
  exact lt_irrefl _ this

lemma pd_congrU {f g : (Dir → ℝ) → ℂ} (h : EqOn f g Uo) (b : Dir) : EqOn (pd b f) (pd b g) Uo := fun k hk => by
  simp only [pd]
  rw [(Filter.eventuallyEq_of_mem (isOpen_Uo.mem_nhds hk) h).fderiv_eq]

lemma contDiffOn_pdU {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (b : Dir) : ContDiffOn ℝ ∞ (pd b f) Uo :=
  (hf.fderiv_of_isOpen isOpen_Uo (m := ∞) (by norm_num)).clm_apply contDiffOn_const

lemma diffU {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (hd : d ∈ Uo) : DifferentiableAt ℝ f d :=
  (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Uo.mem_nhds hd)

lemma pd_cmulU {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (c : ℂ) (b : Dir) (hd : d ∈ Uo) :
    pd b (fun x => c * f x) d = c * pd b f d := pd_const_mul (diffU hf hd) c b

lemma pd2_cmulU {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (c : ℂ) (b : Dir) (hd : d ∈ Uo) :
    pd b (pd b fun x => c * f x) d = c * pd b (pd b f) d := by
  rw [pd_congrU (fun x hx => pd_cmulU hf c b hx) b hd]
  exact pd_cmulU (contDiffOn_pdU hf b) c b hd

lemma pd_addU {f g : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (hg : ContDiffOn ℝ ∞ g Uo) (b : Dir) (hd : d ∈ Uo) :
    pd b (fun x => f x + g x) d = pd b f d + pd b g d := pd_add_at (diffU hf hd) (diffU hg hd) b

lemma pd2_addU {f g : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (hg : ContDiffOn ℝ ∞ g Uo) (b : Dir) (hd : d ∈ Uo) :
    pd b (pd b fun x => f x + g x) d = pd b (pd b f) d + pd b (pd b g) d := by
  rw [pd_congrU (fun x hx => pd_addU hf hg b hx) b hd]
  exact pd_addU (contDiffOn_pdU hf b) (contDiffOn_pdU hg b) b hd

lemma lap_cmul {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (c : ℂ) (hd : d ∈ Uo) :
    lap (fun x => c * f x) d = c * lap f d := by
  unfold lap; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => pd2_cmulU hf c b hd

lemma lap_add {f g : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Uo) (hg : ContDiffOn ℝ ∞ g Uo) (hd : d ∈ Uo) :
    lap (fun x => f x + g x) d = lap f d + lap g d := by
  unfold lap; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => pd2_addU hf hg b hd

/-! ## First derivatives -/

lemma pd_radU (j : ℕ) (hd : d ∈ Uo) (b : Dir) : pd b (rad j) d = -(2 * j : ℂ) * (d b : ℂ) * rad (j + 1) d := by
  have he : esq d ≠ 0 := (Lib.Misc.esq_pos (ne_zero_of_Uo hd)).ne'
  have h : HasDerivAt (fun s : ℝ => (s⁻¹) ^ j) (-(j : ℝ) * ((esq d)⁻¹) ^ (j + 1)) (esq d) := by
    have := (hasDerivAt_inv he).pow j
    refine this.congr_deriv ?_
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, ← inv_pow]
      push_cast
      ring
  rw [show rad j = fun k => ((((fun s : ℝ => (s⁻¹) ^ j) (esq k)) : ℝ) : ℂ) from rfl, pd_comp_esq h]
  unfold rad
  push_cast
  ring

lemma pd_vs (R : ℝ) (hd : d ∈ Uo) (b : Dir) : pd b (vs R) d = (d b : ℂ) * rad 1 d := by
  have he : esq d ≠ 0 := (Lib.Misc.esq_pos (ne_zero_of_Uo hd)).ne'
  have h : HasDerivAt (fun s : ℝ => 1 / 2 * Real.log s - Real.log R) (1 / 2 * (esq d)⁻¹) (esq d) :=
    ((Real.hasDerivAt_log he).const_mul (1 / 2)).sub_const _
  rw [show vs R = fun k => ((((fun s : ℝ => 1 / 2 * Real.log s - Real.log R) (esq k)) : ℝ) : ℂ) from by
    funext k; simp [vs, lgC], pd_comp_esq h]
  unfold rad
  push_cast
  ring

lemma contDiff_coordC (b : Dir) : ContDiff ℝ ∞ fun k : Dir → ℝ => (k b : ℂ) :=
  (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) b)).contDiff

lemma contDiff_rad (j : ℕ) : ContDiffOn ℝ ∞ (rad j) Uo := by
  have h : rad j = fun k => rad 1 k ^ j := by funext k; simp [rad]
  rw [h]
  exact isCl_rad1.1.pow j

lemma rad_mulU (j : ℕ) (hd : d ∈ Uo) : esqC d * rad (j + 1) d = rad j d := by
  have he : esq d ≠ 0 := (Lib.Misc.esq_pos (ne_zero_of_Uo hd)).ne'
  unfold esqC rad
  rw [← ofReal_mul]
  congr 1
  rw [pow_succ]
  field_simp

lemma esqC_sum (d : Dir → ℝ) : esqC d = ∑ b, (d b : ℂ) * d b := by
  unfold esqC esq; push_cast; simp only [pow_two]

/-- `P(d)ς`: the pure second derivative. -/
lemma pd2_mul_vs (R : ℝ) {P g : (Dir → ℝ) → ℂ} {b : Dir} {q : ℂ} (hP : ContDiff ℝ ∞ P) (hg : ∀ d, pd b P d = g d)
    (hq : ∀ d, pd b g d = q) (hd : d ∈ Uo) : pd b (pd b fun d => P d * vs R d) d =
      q * vs R d + 2 * (g d * ((d b : ℂ) * rad 1 d)) + P d * (rad 1 d - 2 * ((d b : ℂ) * d b * rad 2 d)) := by
  have hgc : ContDiff ℝ ∞ g := by
    rw [← funext hg]; exact (hP.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const
  have hvs := (isCl_vs R).1
  have hr := contDiff_rad 1
  have h1 : EqOn (pd b fun d => P d * vs R d) (fun d => g d * vs R d + P d * ((d b : ℂ) * rad 1 d)) Uo := fun x hx => by
    rw [pd_mul_at ((hP.differentiable (by norm_num)) x) (diffU hvs hx), hg, pd_vs R hx]
  have hcr : ContDiffOn ℝ ∞ (fun d : Dir → ℝ => (d b : ℂ) * rad 1 d) Uo := (contDiff_coordC b).contDiffOn.mul hr
  rw [pd_congrU h1 b hd, pd_addU (hgc.contDiffOn.mul hvs) (hP.contDiffOn.mul hcr) b hd,
    pd_mul_at ((hgc.differentiable (by norm_num)) d) (diffU hvs hd),
    pd_mul_at ((hP.differentiable (by norm_num)) d) (diffU hcr hd),
    pd_mul_at ((differentiable_coordC b) d) (diffU hr hd), hq, hg, pd_vs R hd, pd_coord, if_pos rfl, pd_radU 1 hd]
  push_cast; ring

lemma contDiff_esqC : ContDiff ℝ ∞ esqC := ofRealCLM.contDiff.comp contDiff_esq

lemma contDiff_qfC : ContDiff ℝ ∞ qfC :=
  ((contDiff_const.mul ((contDiff_coordC 0).mul (contDiff_coordC 0))).add
    (contDiff_const.mul ((contDiff_coordC 1).mul (contDiff_coordC 1)))).sub contDiff_esqC

lemma contDiff_prp (o : Option Dir) : ContDiff ℝ ∞ (prp o) :=
  ContDiff.sum fun a _ => contDiff_const.mul (contDiff_coordC a)

/-- The signs of `𝔮`. -/
def kq (b : Dir) : ℂ := if b = 0 ∨ b = 1 then 1 else -1

lemma pd_sq (c b : Dir) (d : Dir → ℝ) : pd b (fun d : Dir → ℝ => (d c : ℂ) * d c) d = if c = b then 2 * (d c : ℂ) else 0 := by
  rw [pd_mul_at ((differentiable_coordC c) d) ((differentiable_coordC c) d), pd_coord]
  split_ifs <;> ring

lemma pd_qfC (b : Dir) (d : Dir → ℝ) : pd b qfC d = 2 * kq b * (d b : ℂ) := by
  have hs : ∀ c : Dir, DifferentiableAt ℝ (fun d : Dir → ℝ => (d c : ℂ) * d c) d := fun c =>
    ((differentiable_coordC c) d).mul ((differentiable_coordC c) d)
  have he : DifferentiableAt ℝ (fun d => -1 * esqC d) d :=
    ((contDiff_esqC.differentiable (by norm_num)) d).const_mul (-1)
  have h : qfC = fun d => (2 * ((d 0 : ℂ) * d 0) + 2 * ((d 1 : ℂ) * d 1)) + -1 * esqC d := by
    funext d; unfold qfC; ring
  have h01 : DifferentiableAt ℝ (fun d : Dir → ℝ => 2 * ((d 0 : ℂ) * d 0) + 2 * ((d 1 : ℂ) * d 1)) d :=
    ((hs 0).const_mul 2).add ((hs 1).const_mul 2)
  rw [h, pd_add_at h01 he, pd_add_at ((hs 0).const_mul 2)
    ((hs 1).const_mul 2), pd_const_mul (hs 0), pd_const_mul (hs 1),
    pd_const_mul ((contDiff_esqC.differentiable (by norm_num)) d), pd_sq, pd_sq, pd_esqC]
  unfold kq
  fin_cases b <;> simp <;> ring

lemma pd_lin (c : ℂ) (b : Dir) (d : Dir → ℝ) : pd b (fun d : Dir → ℝ => c * (d b : ℂ)) d = c := by
  rw [pd_const_mul ((differentiable_coordC b) d), pd_coord, if_pos rfl, mul_one]

lemma pd_prp (o : Option Dir) (b : Dir) (d : Dir → ℝ) : pd b (prp o) d = (OmU o (some b) : ℂ) := by
  have h : prp o = fun d => ∑ a : Dir, (OmU o (some a) : ℂ) * (d a : ℂ) := rfl
  simp only [pd, h]
  rw [fderiv_fun_sum fun a _ => ((differentiable_coordC a) d).const_mul _]
  simp only [_root_.sum_apply]
  have h2 : ∀ a : Dir, fderiv ℝ (fun d : Dir → ℝ => (OmU o (some a) : ℂ) * (d a : ℂ)) d (Pi.single b 1) =
      (OmU o (some a) : ℂ) * if a = b then 1 else 0 := fun a => by
    have := pd_const_mul (b := b) (k := d) ((differentiable_coordC a) d) (OmU o (some a) : ℂ)
    rw [pd_coord] at this
    exact this
  simp [h2]

lemma lap_mul_vs (R : ℝ) {P : (Dir → ℝ) → ℂ} {κ : Dir → ℂ} (hP : ContDiff ℝ ∞ P)
    (hg : ∀ b d, pd b P d = 2 * κ b * (d b : ℂ)) (hP2 : P d = ∑ b, κ b * ((d b : ℂ) * d b)) (hd : d ∈ Uo) :
    lap (fun d => P d * vs R d) d = 2 * (∑ b, κ b) * vs R d + 6 * (P d * rad 1 d) := by
  unfold lap
  rw [Finset.sum_congr rfl fun b _ => pd2_mul_vs R hP (hg b) (fun d => pd_lin (2 * κ b) b d) hd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ b, 2 * (2 * κ b * (d b : ℂ) * ((d b : ℂ) * rad 1 d)) = 4 * (P d * rad 1 d) := by
    rw [hP2, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ b : Dir, P d * (rad 1 d - 2 * ((d b : ℂ) * d b * rad 2 d)) = 2 * (P d * rad 1 d) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← esqC_sum, rad_mulU 1 hd]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [e1, e2, ← Finset.sum_mul, Finset.mul_sum]
  ring

lemma lap_esqC (d : Dir → ℝ) : lap esqC d = 8 := by
  unfold lap
  rw [Finset.sum_congr rfl fun b _ => pd2_esqC b b d]
  simp; norm_num

lemma OmU_symm (o o' : Option Dir) : OmU o' o = -OmU o o' := by
  rcases o with _ | i <;> rcases o' with _ | j <;> simp [OmU]
  fin_cases i <;> fin_cases j <;> simp [OmegaM]

lemma sum_OmU (o o' : Option Dir) : ∑ b : Dir, (OmU o (some b) : ℂ) * (OmU o' (some b) : ℂ) = -Om2 o o' := by
  unfold Om2
  rw [Fintype.sum_option]
  have h : OmU o none = 0 := by cases o <;> rfl
  rw [h, ofReal_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [OmU_symm o' (some b)]; push_cast; ring

lemma lap_prp2 (o o' : Option Dir) (d : Dir → ℝ) : lap (fun d => prp o d * prp o' d) d = -(2 * Om2 o o') := by
  have hs : ∀ o x, DifferentiableAt ℝ (prp o) x := fun o x => ((contDiff_prp o).differentiable (by norm_num)) x
  have h : ∀ b, pd b (pd b fun d => prp o d * prp o' d) d = 2 * ((OmU o (some b) : ℂ) * (OmU o' (some b) : ℂ)) := by
    intro b
    have e : (pd b fun d => prp o d * prp o' d) = fun d => (OmU o (some b) : ℂ) * prp o' d + (OmU o' (some b) : ℂ) * prp o d := by
      funext x
      rw [pd_mul_at (hs o x) (hs o' x), pd_prp, pd_prp]; ring
    rw [e, pd_add_at ((hs o' d).const_mul _) ((hs o d).const_mul _), pd_const_mul (hs o' d), pd_const_mul (hs o d),
      pd_prp, pd_prp]
    ring
  unfold lap
  rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.mul_sum, sum_OmU]; ring

/-- **The Laplacian of the second order scalar.** -/
lemma lap_W2 (R : ℝ) (o o' : Option Dir) (hd : d ∈ Uo) :
    lap (W2 R o o') d = -(dO o o' * (1 + qfC d * rad 1 d) / 8) + 2 * vs R d * Om2 o o' := by
  have hv := (isCl_vs R).1
  have c1 := contDiff_esqC.contDiffOn (s := Uo)
  have c2 := (contDiff_qfC.contDiffOn (s := Uo)).mul hv
  have c3 := c1.mul hv
  have c4 := ((contDiff_prp o).mul (contDiff_prp o')).contDiffOn (s := Uo)
  have e : W2 R o o' = fun d => (-(dO o o' / 64) - Om2 o o' / 6) * esqC d + (-(dO o o' / 48) * (qfC d * vs R d) +
      ((Om2 o o' / 4) * (esqC d * vs R d) + (1 / 12) * (prp o d * prp o' d))) := by
    funext d; unfold W2 Zf Qf; ring
  have t4 := contDiffOn_const (c := (1 / 12 : ℂ)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul c4
  have t3 := contDiffOn_const (c := Om2 o o' / 4) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul c3
  have t2 := contDiffOn_const (c := -(dO o o' / 48)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul c2
  have t1 := contDiffOn_const (c := -(dO o o' / 64) - Om2 o o' / 6) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul c1
  rw [e, lap_add t1 (t2.add (t3.add t4)) hd, lap_add t2 (t3.add t4) hd, lap_add t3 t4 hd, lap_cmul c1 _ hd,
    lap_cmul c2 _ hd, lap_cmul c3 _ hd, lap_cmul c4 _ hd, lap_esqC, lap_prp2]
  have q : ∀ d, qfC d = ∑ b, kq b * ((d b : ℂ) * d b) := fun d => by
    unfold qfC; rw [esqC_sum]; simp [Fin.sum_univ_four, kq]; ring
  rw [lap_mul_vs R contDiff_qfC pd_qfC (q d) hd,
    lap_mul_vs R (κ := fun _ => 1) contDiff_esqC (fun b d => by rw [pd_esqC]; ring)
      (by rw [esqC_sum]; simp) hd]
  have h1 := rad_mulU 0 hd
  have h0 : rad 0 d = 1 := by simp [rad]
  rw [h0] at h1
  have k : ∑ b, kq b = 0 := by simp [Fin.sum_univ_four, kq]
  rw [k, h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end YMFlow.M3.Proofs.Kernels
