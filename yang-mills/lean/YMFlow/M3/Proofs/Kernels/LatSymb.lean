module

public import YMFlow.M3.Proofs.Kernels.LatMat

/-!
# l.kernels, helper: the symbol of a product of summable kernels

For kernels `c`, `h` with all moments, `Σ_y e^{-ik·w_y} Σ_{y'} c_{y'} (w(u_{y'}, v_{y-y'})^e/e!) h_{y-y'} = B_e(ĉ, ĥ)`
(`w_y = u_{y'} + v_{y-y'}`): the symbol of the magnetic convolution is the star product of the symbols.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The phase `e^{-ik·u}`. -/
def eph (k u : Dir → ℝ) : ℂ := Complex.exp (-(I * (M3.Extension.kdot k u : ℂ)))

lemma kdot_add (k u v : Dir → ℝ) : M3.Extension.kdot k (u + v) = M3.Extension.kdot k u + M3.Extension.kdot k v := by
  unfold M3.Extension.kdot
  simp [mul_add, Finset.sum_add_distrib]

lemma eph_add (k u v : Dir → ℝ) : eph k (u + v) = eph k u * eph k v := by
  simp only [eph, kdot_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_eph (k u : Dir → ℝ) : ‖eph k u‖ = 1 := norm_exp_neg_I_kdot k u

lemma symb_eq_eph (p : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (k : Dir → ℝ) :
    symb p u k = ∑' z, p z * eph k (u z) := rfl

/-- The shear `(y, y') ↦ (y', y - y')`. -/
def shearE : Pt ℤ × Pt ℤ ≃ Pt ℤ × Pt ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- **The double sum**: `Σ_y (Σ_{y'} c_{y'} h_{y-y'}) e^{-ik·w_y} = ĉ(k)ĥ(k)`. -/
lemma symb_prod {c h : Pt ℤ → ℂ} {u v w : Pt ℤ → Dir → ℝ} (hc : Mom c u) (hh : Mom h v)
    (hw : ∀ y y', w y = u y' + v (y - y')) (k : Dir → ℝ) :
    (∀ y, Summable fun y' => c y' * h (y - y')) ∧
      Summable (fun y => (∑' y', c y' * h (y - y')) * eph k (w y)) ∧
      ∑' y, (∑' y', c y' * h (y - y')) * eph k (w y) = symb c u k * symb h v k := by
  set F : Pt ℤ × Pt ℤ → ℂ := fun p => c p.1 * eph k (u p.1) * (h p.2 * eph k (v p.2))
  have hF : Summable fun p => ‖F p‖ := by
    have h1 : Summable fun p : Pt ℤ × Pt ℤ => ‖c p.1‖ * ‖h p.2‖ :=
      Summable.mul_of_nonneg hc.summable_norm hh.summable_norm (fun _ => norm_nonneg _) fun _ => norm_nonneg _
    refine h1.congr fun p => ?_
    simp only [F, norm_mul, norm_eph, mul_one]
  have hG : Summable fun p => F (shearE p) := (shearE.summable_iff.2 hF.of_norm)
  have eG : ∀ y y', F (shearE (y, y')) = c y' * h (y - y') * eph k (w y) := fun y y' => by
    simp only [F, shearE, Equiv.coe_fn_mk, hw y y', eph_add]
    ring
  have hslice : ∀ y, Summable fun y' => c y' * h (y - y') * eph k (w y) := fun y =>
    (hG.prod_factor y).congr fun y' => eG y y'
  have hs1 : ∀ y, Summable fun y' => c y' * h (y - y') := fun y => by
    have := (hslice y).mul_right (eph k (w y))⁻¹
    refine this.congr fun y' => ?_
    have hne : eph k (w y) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have e1 : ∀ y, (∑' y', c y' * h (y - y')) * eph k (w y) = ∑' y', F (shearE (y, y')) := fun y => by
    rw [← tsum_mul_right]
    exact tsum_congr fun y' => (eG y y').symm
  have hsum : Summable fun y => ∑' y', F (shearE (y, y')) := hG.prod
  refine ⟨hs1, hsum.congr fun y => (e1 y).symm, ?_⟩
  rw [tsum_congr e1, ← hG.tsum_prod, shearE.tsum_eq F]
  rw [symb_eq_eph, symb_eq_eph, tsum_mul_tsum_of_summable_norm]
  · exact (summable_symb hc k).norm
  · exact (summable_symb hh k).norm

/-- Linear combinations of double sums. -/
lemma symb_prod_sum {r : ℕ} (α : Fin r → ℂ) {c h : Fin r → Pt ℤ → ℂ} {u v w : Pt ℤ → Dir → ℝ}
    (hc : ∀ i, Mom (c i) u) (hh : ∀ i, Mom (h i) v) (hw : ∀ y y', w y = u y' + v (y - y')) (k : Dir → ℝ) :
    (∀ y, Summable fun y' => ∑ i, α i * (c i y' * h i (y - y'))) ∧
      Summable (fun y => (∑' y', ∑ i, α i * (c i y' * h i (y - y'))) * eph k (w y)) ∧
      ∑' y, (∑' y', ∑ i, α i * (c i y' * h i (y - y'))) * eph k (w y) =
        ∑ i, α i * (symb (c i) u k * symb (h i) v k) := by
  have H := fun i => symb_prod (hc i) (hh i) hw k
  have e1 : ∀ y, (∑' y', ∑ i, α i * (c i y' * h i (y - y'))) * eph k (w y) =
      ∑ i, α i * ((∑' y', c i y' * h i (y - y')) * eph k (w y)) := fun y => by
    rw [Summable.tsum_finsetSum fun i _ => ((H i).1 y).mul_left _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left]
    ring
  have hs2 : Summable fun y => ∑ i, α i * ((∑' y', c i y' * h i (y - y')) * eph k (w y)) :=
    summable_sum fun i _ => (H i).2.1.mul_left _
  refine ⟨fun y => summable_sum fun i _ => ((H i).1 y).mul_left _, hs2.congr fun y => (e1 y).symm, ?_⟩
  rw [tsum_congr e1, Summable.tsum_finsetSum fun i _ => (H i).2.1.mul_left _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left, (H i).2.2]

lemma pd_const_mul {f : (Dir → ℝ) → ℂ} {k : Dir → ℝ} (hf : DifferentiableAt ℝ f k) (a : ℂ) (b : Dir) :
    pd b (fun k => a * f k) k = a * pd b f k := by
  simp only [pd]
  rw [fderiv_const_mul hf]
  rfl

lemma pd_symb {h : Pt ℤ → ℂ} {v : Pt ℤ → Dir → ℝ} (hh : Mom h v) (b : Dir) :
    pd b (symb h v) = fun k => -I * symb (cU h v b) v k := by
  funext k
  have e := symb_mul_coord hh b k
  have e' : symb (cU h v b) v k = I * pd b (symb h v) k := e
  rw [e', ← mul_assoc]
  simp

lemma pd_pd_symb {h : Pt ℤ → ℂ} {v : Pt ℤ → Dir → ℝ} (hh : Mom h v) (b c : Dir) (k : Dir → ℝ) :
    pd c (pd b (symb h v)) k = -symb (cU (cU h v b) v c) v k := by
  rw [pd_symb hh b, pd_const_mul ((contDiff_symb (hh.cU b)).differentiable (by simp) k), pd_symb (hh.cU b) c]
  simp only [← mul_assoc]
  ring_nf
  simp

/-- **The symbol of one weighted product.** -/
lemma symb_convE {c h : Pt ℤ → ℂ} {u v w : Pt ℤ → Dir → ℝ} (hc : Mom c u) (hh : Mom h v)
    (hw : ∀ y y', w y = u y' + v (y - y')) {e : ℕ} (he : e ≤ 2) (k : Dir → ℝ) :
    (∀ y, Summable fun y' => c y' * ((wE e (u y') (v (y - y')) : ℂ) * h (y - y'))) ∧
      Summable (fun y => (∑' y', c y' * ((wE e (u y') (v (y - y')) : ℂ) * h (y - y'))) * eph k (w y)) ∧
      ∑' y, (∑' y', c y' * ((wE e (u y') (v (y - y')) : ℂ) * h (y - y'))) * eph k (w y) =
        Bsym e c u (symb h v) k := by
  interval_cases e
  · have H := symb_prod_sum ![1] (c := ![c]) (h := ![h]) (fun i => by fin_cases i; exact hc)
      (fun i => by fin_cases i; exact hh) hw k
    have ee : ∀ y y', c y' * ((wE 0 (u y') (v (y - y')) : ℂ) * h (y - y')) =
        ∑ i, ![(1 : ℂ)] i * (![c] i y' * ![h] i (y - y')) := fun y y' => by simp [wE]
    simp only [ee]
    refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩
    simp [Bsym]
  · have H := symb_prod_sum ![1 / 2, -(1 / 2)] (c := ![cU c u 0, cU c u 1]) (h := ![cU h v 1, cU h v 0])
      (fun i => by fin_cases i <;> exact hc.cU _) (fun i => by fin_cases i <;> exact hh.cU _) hw k
    have ee : ∀ y y', c y' * ((wE 1 (u y') (v (y - y')) : ℂ) * h (y - y')) =
        ∑ i, ![(1 / 2 : ℂ), -(1 / 2)] i * (![cU c u 0, cU c u 1] i y' * ![cU h v 1, cU h v 0] i (y - y')) :=
      fun y y' => by simp [wE, wW, cU, Fin.sum_univ_two]; ring
    simp only [ee]
    refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩
    simp only [Fin.sum_univ_two, Bsym, B1, pd_symb hh]
    simp
    ring_nf
    simp only [I_sq]
    ring
  · have H := symb_prod_sum ![1 / 8, -(2 / 8), 1 / 8]
      (c := ![cU (cU c u 0) u 0, cU (cU c u 1) u 0, cU (cU c u 1) u 1])
      (h := ![cU (cU h v 1) v 1, cU (cU h v 1) v 0, cU (cU h v 0) v 0])
      (fun i => by fin_cases i <;> exact (hc.cU _).cU _) (fun i => by fin_cases i <;> exact (hh.cU _).cU _) hw k
    have ee : ∀ y y', c y' * ((wE 2 (u y') (v (y - y')) : ℂ) * h (y - y')) =
        ∑ i, ![(1 / 8 : ℂ), -(2 / 8), 1 / 8] i * (![cU (cU c u 0) u 0, cU (cU c u 1) u 0, cU (cU c u 1) u 1] i y' *
          ![cU (cU h v 1) v 1, cU (cU h v 1) v 0, cU (cU h v 0) v 0] i (y - y')) :=
      fun y y' => by simp [wE, wW, cU, Fin.sum_univ_three]; ring
    simp only [ee]
    refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩
    simp only [Fin.sum_univ_three, Bsym, B2, pd_pd_symb hh]
    simp
    ring_nf

/-! ## The symbol of the magnetic convolution of two translation invariant kernels -/

section Conv

variable {N : ℕ} {S S' S'' T T' T'' : Type} [Fintype T'] [DecidableEq T'] {dS : SiteData S} {dS' : SiteData S'}
    {dS'' : SiteData S''} {Ls : LatSite S T} {Ls' : LatSite S' T'} {Ls'' : LatSite S'' T''}
    {f : ℕ → S → S' → LieEnd N} {h : ℕ → S' → S'' → LieEnd N}

omit [Fintype T'] [DecidableEq T'] in
lemma uY_add (Ls : LatSite S T) (Ls' : LatSite S' T') (Ls'' : LatSite S'' T'') (τ : T) (τ' : T') (τ'' : T'')
    (y y' : Pt ℤ) : uY Ls Ls'' τ τ'' y = uY Ls Ls' τ τ' y' + uY Ls' Ls'' τ' τ'' (y - y') := by
  simp only [uY, ptR_sub]
  abel

lemma re_tsum_ofReal (R : Pt ℤ → ℝ) : (((∑' y, (R y : ℂ)).re : ℝ) : ℂ) = ∑' y, (R y : ℂ) := by
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

lemma re_tsum_ofReal3 (a b c : Pt ℤ → ℝ) :
    (((∑' y, (a y : ℂ) * ((b y : ℂ) * (c y : ℂ))).re : ℝ) : ℂ) = ∑' y, (a y : ℂ) * ((b y : ℂ) * (c y : ℂ)) := by
  have e : ∀ y, (a y : ℂ) * ((b y : ℂ) * (c y : ℂ)) = ((a y * (b y * c y) : ℝ) : ℂ) := fun y => by push_cast; ring
  simp only [e]
  exact re_tsum_ofReal _

lemma conv_site (X : Lie N) (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    (hh : ∀ b, TIK Ls' Ls'' (h b)) (m : ℕ) (τ : T) (τ'' : T'') (y : Pt ℤ)
    (hs : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ β τ', Summable fun y' => cKer Ls Ls' (f a) τ τ' γ δ y' *
      ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) * cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y')))
    (α β : LieIdx N) :
    ((Lib.Resolvent.conv X dS dS' dS'' f h m (Ls.site 0 τ) (Ls''.site (-y) τ'') α β : ℝ) : ℂ) =
      ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ, ∑ τ',
        (((adMat X ^ e) α γ : ℝ) : ℂ) * ∑' y', cKer Ls Ls' (f a) τ τ' γ δ y' *
          ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) * cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y')) := by
  set s := Ls.site 0 τ
  set s'' := Ls''.site (-y) τ''
  have key : ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ β, _ := fun e he a ha γ δ β =>
    tsum_site_re Ls' (fun s' => wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') *
      (f a s s' γ δ * h (m - e - a) s' s'' δ β)) _ 0
      (hs e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ β) fun τ' y' => by
        have h1 := pos_sub_site Ls Ls' s y' τ'
        have h2 := pos_sub_site Ls' Ls'' (Ls'.site (0 - y') τ') (y - y') τ''
        rw [Ls.cell_site, Ls.ty_site] at h1
        rw [Ls'.cell_site, Ls'.ty_site, show 0 - y' - (y - y') = -y by abel] at h2
        simp only [hp, hp', hp'', h1, h2, s'', cKer]
        rw [hh (m - e - a) (Ls'.site (0 - y') τ'), Ls'.ty_site, Ls'.cell_site, Ls''.cell_site, Ls''.ty_site,
          show -y - (0 - y') = -(y - y') by abel, show (0 : Pt ℤ) - y' = -y' by abel]
        simp only [Complex.re_ofReal_mul, s]
        simp only [Complex.ofReal_re]
        ring
  have hT : ∀ α β, ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ,
      Summable fun s' => (adMat X ^ e) α γ * (wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') *
        (f a s s' γ δ * h (m - e - a) s' s'' δ β)) := fun α β e he a ha γ δ =>
    (key e he a ha γ δ β).1.mul_left _
  have hM : Summable fun s' => Lib.Resolvent.convTerm X dS dS' dS'' f h m s s' s'' := by
    refine Lib.Resolvent.summable_mat fun α β => ?_
    simp only [convTerm_apply]
    exact summable_sum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
      hT α β e he a ha γ δ
  have hreal : Lib.Resolvent.conv X dS dS' dS'' f h m s s'' α β = ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1),
      ∑ γ, ∑ δ, (adMat X ^ e) α γ * ∑ τ', (∑' y', cKer Ls Ls' (f a) τ τ' γ δ y' *
        ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) *
          cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y'))).re := by
    rw [Lib.Resolvent.conv, mat_tsum_apply hM]
    simp only [convTerm_apply]
    rw [Summable.tsum_finsetSum fun e he => summable_sum fun a ha => summable_sum fun γ _ =>
      summable_sum fun δ _ => hT α β e he a ha γ δ]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Summable.tsum_finsetSum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Summable.tsum_finsetSum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Summable.tsum_finsetSum fun δ _ => hT α β e he a ha γ δ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [tsum_mul_left, (key e he a ha γ δ β).2]
  have e1 : ∀ e a γ δ τ' y', cKer Ls Ls' (f a) τ τ' γ δ y' *
      ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) *
        cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y')) = ((f a (Ls.site 0 τ) (Ls'.site (-y') τ') γ δ *
          (wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) *
            h (m - e - a) (Ls'.site 0 τ') (Ls''.site (-(y - y')) τ'') δ β) : ℝ) : ℂ) := fun e a γ δ τ' y' => by
    simp only [cKer]; push_cast; ring
  rw [hreal]
  simp only [e1]
  push_cast
  simp only [re_tsum_ofReal3, Finset.mul_sum]

/-- **The symbol of the magnetic convolution** is the star product of the symbols. -/
theorem symb_conv (X : Lie N) (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    (hh : ∀ b, TIK Ls' Ls'' (h b)) (hf : ∀ a ≤ 2, MomK Ls Ls' (f a)) (hhm : ∀ b ≤ 2, MomK Ls' Ls'' (h b))
    {m : ℕ} (hm : m ≤ 2) (τ : T) (τ'' : T'') (α β : LieIdx N) (k : Dir → ℝ) :
    (Summable fun y => cKer Ls Ls'' (Lib.Resolvent.conv X dS dS' dS'' f h m) τ τ'' α β y * eph k (uY Ls Ls'' τ τ'' y)) ∧
    symb (cKer Ls Ls'' (Lib.Resolvent.conv X dS dS' dS'' f h m) τ τ'' α β) (uY Ls Ls'' τ τ'') k =
      SS X Ls Ls' f (fun b τ' τ'' δ β => symb (cKer Ls' Ls'' (h b) τ' τ'' δ β) (uY Ls' Ls'' τ' τ'')) m τ τ'' α β k := by
  have H : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ β τ', _ := fun e he a ha γ δ β τ' =>
    symb_convE (hf a (by omega) τ τ' γ δ) (hhm (m - e - a) (by omega) τ' τ'' δ β)
      (uY_add Ls Ls' Ls'' τ τ' τ'') (e := e) (by omega) k
  have e1 : ∀ y, cKer Ls Ls'' (Lib.Resolvent.conv X dS dS' dS'' f h m) τ τ'' α β y * eph k (uY Ls Ls'' τ τ'' y) =
      ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ, ∑ τ',
        (((adMat X ^ e) α γ : ℝ) : ℂ) * ((∑' y', cKer Ls Ls' (f a) τ τ' γ δ y' *
          ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) *
            cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y'))) * eph k (uY Ls Ls'' τ τ'' y)) := fun y => by
    rw [cKer, conv_site X hp hp' hp'' hh m τ τ'' y (fun e he a ha γ δ β τ' => (H e he a ha γ δ β τ').1 y)]
    simp only [Finset.sum_mul, mul_assoc]
  have hs : ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ τ', Summable fun y =>
      (((adMat X ^ e) α γ : ℝ) : ℂ) * ((∑' y', cKer Ls Ls' (f a) τ τ' γ δ y' *
        ((wE e (uY Ls Ls' τ τ' y') (uY Ls' Ls'' τ' τ'' (y - y')) : ℂ) *
          cKer Ls' Ls'' (h (m - e - a)) τ' τ'' δ β (y - y'))) * eph k (uY Ls Ls'' τ τ'' y)) :=
    fun e he a ha γ δ τ' => (H e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ β τ').2.1.mul_left _
  have hsum : Summable fun y => cKer Ls Ls'' (Lib.Resolvent.conv X dS dS' dS'' f h m) τ τ'' α β y * eph k (uY Ls Ls'' τ τ'' y) :=
    (summable_sum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
      summable_sum fun τ' _ => hs e he a ha γ δ τ').congr fun y => (e1 y).symm
  refine ⟨hsum, ?_⟩
  rw [symb_eq_eph, tsum_congr e1]
  unfold SS
  rw [Summable.tsum_finsetSum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
    summable_sum fun τ' _ => hs e he a ha γ δ τ']
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Summable.tsum_finsetSum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
    summable_sum fun τ' _ => hs e he a ha γ δ τ']
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Summable.tsum_finsetSum fun γ _ => summable_sum fun δ _ => summable_sum fun τ' _ => hs e he a ha γ δ τ']
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Summable.tsum_finsetSum fun δ _ => summable_sum fun τ' _ => hs e he a ha γ δ τ']
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Summable.tsum_finsetSum fun τ' _ => hs e he a ha γ δ τ']
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [tsum_mul_left, (H e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ β τ').2.2]

end Conv

end YMFlow.M3.Proofs.Kernels
