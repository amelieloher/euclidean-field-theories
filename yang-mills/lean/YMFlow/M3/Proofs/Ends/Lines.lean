module

public import YMFlow.M3.Proofs.Ends.CoefSize
public import YMFlow.M3.Proofs.Ends.NineSum

/-!
# l.ends, helper: the retained line as a kernel on the joint sites (B:632)

`lnK R` is the retained kernel `F R` between the retained links for `R ≥ 4`, and the line `|s||s'|G̊_R` of the continuum elsewhere. It has the size `R⁻²` and
differs from the continuum line by a kernel of the size `R⁻⁴` (`lnK_size`, `lnK_lead2`, `lnK_lead`, `lnK_leadR`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open scoped ContDiff

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)
open YMFlow.Lib.Resolvent (frameK frameK_apply eq_frameK smM_frameFun tcM_frameFun)

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The retained links: an inclusion `ι` in the joint links, whose image is the set of the links of the types `rT`. -/
structure RetOk (b : ℕ) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (rT : STyp → Prop) : Prop where
  inj : Function.Injective ι
  typ : ∀ s : JSite, rT (sType b s) ↔ ∃ e, s = .inl (ι e)
  pos : ∀ e, dR.pos e = (jointSiteSites b).pos (.inl (ι e))

/-- The frame coefficients of the retained kernel. -/
@[expose] def cfR (X : Lie N) (dR : SiteData (Link ℤ)) (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (R : ℝ) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) : ℝ :=
  taylorCoeff j fun t => (F R).frame X dR dR t e e' α β

/-- **The retained kernel is the continuum line up to `O₀`** (l.kernels (i), x.scaling (iii)). -/
@[expose] def LineOk (b : ℕ) (X : Lie N) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (F : ℝ → TKer N (Link ℤ) (Link ℤ)) : Prop :=
  ∃ C : ℝ, ∃ Cq : ℕ → ℝ, ∃ Fn : ℝ → Fin 3 → STyp → STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ, ∀ R : ℝ, 2 ≤ R → ∀ j : Fin 3,
    (∀ e e' α β, enorm4 (jd b (.inl (ι e)) (.inl (ι e'))) ≤ 1 →
      |cfR X dR F R j e e' α β - led b X R j (.inl (ι e)) (.inl (ι e')) α β| ≤ C * (1 + Real.log R) ^ C) ∧
    (∀ e e' α β, 1 ≤ enorm4 (jd b (.inl (ι e)) (.inl (ι e'))) →
      cfR X dR F R j e e' α β - led b X R j (.inl (ι e)) (.inl (ι e')) α β =
        Fn R j (sType b (.inl (ι e))) (sType b (.inl (ι e'))) α β (jd b (.inl (ι e)) (.inl (ι e')))) ∧
    ∀ τ τ' α β, ContDiff ℝ ∞ (Fn R j τ τ' α β) ∧ ∀ (q : ℕ) (x : Dir → ℝ), 1 ≤ enorm4 x →
      ‖iteratedFDeriv ℝ q (Fn R j τ τ' α β) x‖ ≤ Cq q * enorm4 x ^ (((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 x)) ^ C

open scoped Classical in
/-- The coefficients of the line minus those of the continuum line. -/
@[expose] def dif (b : ℕ) (X : Lie N) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (R : ℝ) (j : Fin 3)
    (s s' : JSite) (α β : LieIdx N) : ℝ :=
  if h : 4 ≤ R ∧ ∃ p : Link ℤ × Link ℤ, s = .inl (ι p.1) ∧ s' = .inl (ι p.2) then
    cfR X dR F R j h.2.choose.1 h.2.choose.2 α β - led b X R j s s' α β else 0

variable {ι : Link ℤ → JLink} {dR : SiteData (Link ℤ)} {rT : STyp → Prop} {F : ℝ → TKer N (Link ℤ) (Link ℤ)}

theorem dif_ret (h : RetOk b ι dR rT) {R : ℝ} (hR : 4 ≤ R) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    dif b X ι dR F R j (.inl (ι e)) (.inl (ι e')) α β = cfR X dR F R j e e' α β - led b X R j (.inl (ι e)) (.inl (ι e')) α β := by
  have q : 4 ≤ R ∧ ∃ p : Link ℤ × Link ℤ, (Sum.inl (ι e) : JSite) = .inl (ι p.1) ∧ (Sum.inl (ι e') : JSite) = .inl (ι p.2) := ⟨hR, (e, e'), rfl, rfl⟩
  unfold dif
  rw [dif_pos q]
  have h1 : e = q.2.choose.1 := h.inj (Sum.inl_injective q.2.choose_spec.1)
  have h2 : e' = q.2.choose.2 := h.inj (Sum.inl_injective q.2.choose_spec.2)
  rw [← h1, ← h2]

theorem dif_off {R : ℝ} {s s' : JSite} (h : ¬(4 ≤ R ∧ ∃ p : Link ℤ × Link ℤ, s = .inl (ι p.1) ∧ s' = .inl (ι p.2))) (j : Fin 3) (α β : LieIdx N) :
    dif b X ι dR F R j s s' α β = 0 := dif_neg h

/-- `(log R + log(2 + r))^C` on `1 ≤ r ≤ 4R`. -/
theorem log_le {R r : ℝ} (hR : 2 ≤ R) (hr0 : 0 ≤ r) : 1 ≤ Real.log R + Real.log (2 + r) ∧ Real.log R + Real.log (2 + r) ≤ 2 * (R + r) ∧
    (r ≤ 4 * R → Real.log R + Real.log (2 + r) ≤ 4 * (1 + Real.log R)) := by
  have hR0 : 0 < R := by linarith
  refine ⟨?_, ?_, fun hr => ?_⟩
  · have h1 : Real.log 2 ≤ Real.log R := Real.log_le_log two_pos hR
    have h2 : Real.log 2 ≤ Real.log (2 + r) := Real.log_le_log two_pos (by linarith)
    have := Real.log_two_gt_d9
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hR0
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + r)
    linarith
  · have h2 : Real.log (2 + r) ≤ Real.log (5 * R) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hR0.ne'] at h2
    have h3 : Real.log 5 ≤ 3 := by
      have : Real.log 5 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      push_cast at *
      linarith
    have h4 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)
    linarith

open scoped Classical in
/-- **The difference of the line and the continuum line has the size `R⁻⁴`.** -/
theorem dif_cs (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) : CS b (dif b X ι dR F) fun R => R⁻¹ ^ 4 := by
  obtain ⟨C, Cq, Fn, hF⟩ := hF
  refine ⟨⟨fun τ τ' α β R j x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0, fun R hR j s s' α β u v => ?_, fun τ τ' α β => ?_⟩, ?_⟩
  · by_cases q : 4 ≤ R ∧ rT (sType b s) ∧ rT (sType b s')
    · show _ = if 4 ≤ R ∧ rT (sType b s) ∧ rT (sType b s') then _ else _
      rw [if_pos q]
      obtain ⟨hR4, h1, h2⟩ := q
      obtain ⟨e, rfl⟩ := (h.typ s).1 h1
      obtain ⟨e', rfl⟩ := (h.typ s').1 h2
      rw [dif_ret h hR4]
      exact (hF R hR j).2.1 e e' α β (by linarith)
    · show _ = if 4 ≤ R ∧ rT (sType b s) ∧ rT (sType b s') then _ else _
      rw [if_neg q, dif_off fun ⟨hR4, p, e1, e2⟩ => q ⟨hR4, (h.typ s).2 ⟨p.1, e1⟩, (h.typ s').2 ⟨p.2, e2⟩⟩]
  · refine ⟨fun R _ => by positivity, max C 0, fun q => |Cq q| * 4 ^ (4 + q) * 4 ^ max C 0, fun R hR j x u v => ?_⟩
    have hR0 : 0 < R := by linarith
    have l0 := zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR)
    by_cases q : 4 ≤ R ∧ rT τ ∧ rT τ'
    · have e : (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) = Fn R j τ τ' α β := funext fun x => if_pos q
      show ContDiffAt ℝ ∞ (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) x ∧ ∀ k : ℕ,
        ‖iteratedFDeriv ℝ k (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) x‖ ≤ _
      rw [e]
      obtain ⟨c1, d1⟩ := (hF R hR j).2.2 τ τ' α β
      refine ⟨c1.contDiffAt, fun k => ?_⟩
      have x1 : 1 ≤ enorm4 x := by linarith [q.1]
      have x0 : 0 < enorm4 x := by linarith
      obtain ⟨g1, -, g3⟩ := log_le hR x0.le
      have hj : (j : ℕ) ≤ 2 := by omega
      have hj' : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hj
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have a0 : ((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - k ≤ 0 := by push_cast; linarith
      have p1 : enorm4 x ^ (((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - k) ≤ 4 ^ (4 + k) * (R⁻¹ ^ 4 * R ^ (-(k : ℝ)) * R ^ (2 * (j : ℕ))) := by
        refine (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < R / 4) u a0).trans ?_
        rw [Real.div_rpow hR0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
        have e1 : R ^ (((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - k) = R⁻¹ ^ 4 * R ^ (-(k : ℝ)) * R ^ (2 * (j : ℕ)) := by
          rw [← Real.rpow_natCast R (2 * (j : ℕ)), inv_pow, ← Real.rpow_natCast R 4, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
          congr 1; push_cast; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast (4 : ℝ) (4 + k)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _; linarith)
      have p2 : (Real.log R + Real.log (2 + enorm4 x)) ^ C ≤ 4 ^ max C 0 * (1 + Real.log R) ^ max C 0 := by
        rw [← Real.mul_rpow (by norm_num) l0]
        exact (Real.rpow_le_rpow_of_exponent_le g1 (le_max_left C 0)).trans (Real.rpow_le_rpow (by linarith) (g3 v) (le_max_right _ _))
      refine (d1 k x x1).trans ?_
      have c0 : 0 ≤ (Real.log R + Real.log (2 + enorm4 x)) ^ C := Real.rpow_nonneg (by linarith) _
      have x2 : 0 ≤ enorm4 x ^ (((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - k) := Real.rpow_nonneg x0.le _
      calc _ ≤ |Cq k| * (4 ^ (4 + k) * (R⁻¹ ^ 4 * R ^ (-(k : ℝ)) * R ^ (2 * (j : ℕ)))) * (4 ^ max C 0 * (1 + Real.log R) ^ max C 0) :=
            mul_le_mul (mul_le_mul (le_abs_self _) p1 x2 (abs_nonneg _)) p2 c0 (by positivity)
        _ = _ := by ring
    · have e : (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) = fun _ => 0 := funext fun x => if_neg q
      show ContDiffAt ℝ ∞ (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) x ∧ ∀ k : ℕ,
        ‖iteratedFDeriv ℝ k (fun x => if 4 ≤ R ∧ rT τ ∧ rT τ' then Fn R j τ τ' α β x else 0) x‖ ≤ _
      rw [e]
      refine ⟨contDiffAt_const, fun k => ?_⟩
      rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
  · set C' := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set A := |C| + |Cq 0| * 2 ^ C' with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨max A (C' + 4), le_max_of_le_right (by linarith), fun R hR j s s' α β => ?_⟩
    have hR0 : 0 < R := by linarith
    have d0 := enorm4_nonneg (jd b s s')
    have m1 : 1 ≤ R + enorm4 (jd b s s') := by linarith
    have m0 : 0 < R + enorm4 (jd b s s') := by linarith
    by_cases q : 4 ≤ R ∧ ∃ p : Link ℤ × Link ℤ, s = .inl (ι p.1) ∧ s' = .inl (ι p.2)
    swap
    · rw [dif_off q, abs_zero]; positivity
    obtain ⟨hR4, ⟨e, e'⟩, rfl, rfl⟩ := q
    rw [dif_ret h hR4]
    obtain ⟨h1, h2, h3⟩ := hF R hR j
    have key : |cfR X dR F R j e e' α β - led b X R j (.inl (ι e)) (.inl (ι e')) α β| ≤ A * (R + enorm4 (jd b (.inl (ι e)) (.inl (ι e')))) ^ C' := by
      set r := enorm4 (jd b (.inl (ι e)) (.inl (ι e'))) with hr
      have t0 : 0 ≤ |Cq 0| * 2 ^ C' := by positivity
      rcases le_total r 1 with q | q
      · refine (h1 e e' α β q).trans ?_
        have hl := Lib.Taylor.one_le_one_add_log hR
        have hl2 : 1 + Real.log R ≤ R + r := by linarith [Real.log_le_sub_one_of_pos hR0]
        calc _ ≤ |C| * (1 + Real.log R) ^ C := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ |C| * (R + r) ^ C' := mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)).trans (Real.rpow_le_rpow (by linarith) hl2 hC0)) (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg m0.le _)
      · rw [h2 e e' α β q]
        have := (h3 (sType b (.inl (ι e))) (sType b (.inl (ι e'))) α β).2 0 _ q
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        refine this.trans ?_
        rw [← hr]
        obtain ⟨g1, g2, -⟩ := log_le hR d0
        have hj : (j : ℕ) ≤ 2 := by omega
        have hj' : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hj
        have p1 : r ^ (((0 : ℤ) : ℝ) - 4 + 2 * (j : ℕ) - ((0 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos q (by push_cast; linarith)
        have p2 : (Real.log R + Real.log (2 + r)) ^ C ≤ 2 ^ C' * (R + r) ^ C' := by
          rw [← Real.mul_rpow (by norm_num) m0.le]
          exact (Real.rpow_le_rpow_of_exponent_le g1 (le_max_left C 0)).trans (Real.rpow_le_rpow (by linarith) g2 hC0)
        calc _ ≤ |Cq 0| * 1 * (2 ^ C' * (R + r) ^ C') :=
              mul_le_mul (mul_le_mul (le_abs_self _) p1 (Real.rpow_nonneg d0 _) (abs_nonneg _)) p2 (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = |Cq 0| * 2 ^ C' * (R + r) ^ C' := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by have := abs_nonneg C; linarith) (Real.rpow_nonneg m0.le _)
    refine key.trans ?_
    set M := R + enorm4 (jd b (.inl (ι e)) (.inl (ι e')))
    have k2 : 1 ≤ R⁻¹ ^ 4 * M ^ 4 := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [inv_mul_eq_div, le_div_iff₀ hR0]; linarith
    calc A * M ^ C' ≤ A * M ^ C' * (R⁻¹ ^ 4 * M ^ 4) := le_mul_of_one_le_right (by positivity) k2
      _ = A * R⁻¹ ^ 4 * M ^ (C' + 4) := by
          rw [Real.rpow_add m0, show M ^ (4 : ℝ) = M ^ 4 by rw [← Real.rpow_natCast]; norm_num]; ring
      _ ≤ max A (C' + 4) * R⁻¹ ^ 4 * M ^ max A (C' + 4) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _

/-! ## The kernel -/

/-- The coefficients of the line. -/
@[expose] def lam (b : ℕ) (X : Lie N) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (R : ℝ) (k : ℕ) (s s' : JSite) : LieEnd N :=
  fun α β => if h : k < 3 then led b X R ⟨k, h⟩ s s' α β + dif b X ι dR F R ⟨k, h⟩ s s' α β else 0

/-- **The line.** -/
@[expose] def lnK (b : ℕ) (X : Lie N) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (R : ℝ) : TKer N JSite JSite :=
  frameK X (jointSiteSites b) (jointSiteSites b) (lam b X ι dR F R)

theorem lnK_coef (R : ℝ) (j : Fin 3) (s s' : JSite) (α β : LieIdx N) :
    taylorCoeff j (fun t => (lnK b X ι dR F R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
      led b X R j s s' α β + dif b X ι dR F R j s s' α β := by
  have h := YMFlow.Lib.Taylor.tcM_frame_ofFrame X (jointSiteSites b) (jointSiteSites b) (YMFlow.Lib.Resolvent.frameFun (lam b X ι dR F R)) s s'
    (smM_frameFun _ s s') j
  rw [tcM_frameFun _ s s' (by omega)] at h
  refine (congrFun (congrFun h α) β).trans ?_
  exact dif_pos j.2

theorem poly_entry (a : ℝ) (q : Fin 3 → LieEnd N) (t : ℝ) (α β : LieIdx N) :
    (a • ∑ j : Fin 3, (t ^ (j : ℕ)) • q j) α β = ∑ i : Fin 3, t ^ (i : ℕ) * (a * q i α β) := by
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]; ring

/-- The coefficients of a kernel given by a polynomial in transport frames. -/
theorem poly_coef (Q : ℝ → Fin 3 → JSite → JSite → LieIdx N → LieIdx N → ℝ) (a : JSite → JSite → ℝ) (R : ℝ) (j : Fin 3) (s s' : JSite) (α β : LieIdx N) :
    taylorCoeff j (fun t => (TKer.ofFrame X (jointSiteSites b) (jointSiteSites b) fun t s s' =>
      a s s' • ∑ j : Fin 3, (t ^ (j : ℕ)) • (fun α β => Q R j s s' α β : LieEnd N)).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
        a s s' * Q R j s s' α β := by
  have hs : YMFlow.Lib.Taylor.SmM fun t : ℝ => a s s' • ∑ j : Fin 3, (t ^ (j : ℕ)) • (fun α β => Q R j s s' α β : LieEnd N) := fun α β => by
    have h : ContDiff ℝ 2 fun t : ℝ => ∑ i : Fin 3, t ^ (i : ℕ) * (a s s' * Q R i s s' α β) :=
      ContDiff.sum fun i _ => (contDiff_id.pow _).mul contDiff_const
    exact (congrArg (ContDiff ℝ 2) (funext fun t => poly_entry (a s s') (fun j => Q R j s s') t α β)).mpr h
  have h := YMFlow.Lib.Taylor.tcM_frame_ofFrame X (jointSiteSites b) (jointSiteSites b) (fun t s s' =>
      a s s' • ∑ j : Fin 3, (t ^ (j : ℕ)) • (fun α β => Q R j s s' α β : LieEnd N)) s s' hs j
  refine (congrFun (congrFun h α) β).trans ((congrArg (taylorCoeff j) (funext fun t => poly_entry (a s s') (fun j => Q R j s s') t α β)).trans ?_)
  rw [YMFlow.Lib.Taylor.taylorCoeff_sum _ (f := fun (i : Fin 3) t => t ^ (i : ℕ) * (a s s' * Q R i s s' α β))
    (fun i => (contDiff_id.pow _).mul contDiff_const) (by omega),
    Finset.sum_eq_single j]
  · rw [YMFlow.Lib.Taylor.taylorCoeff_pow_mul, if_pos rfl]
  · intro i _ hi
    rw [YMFlow.Lib.Taylor.taylorCoeff_pow_mul, if_neg fun q => hi (Fin.ext q.symm)]
  · exact fun q => absurd (Finset.mem_univ _) q

/-- **The size of the line.** -/
theorem lnK_size (hb : 0 < b) (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (lnK b X ι dR F) fun R => R⁻¹ ^ 2 := by
  refine hasSize_of_cs (fun R _ j s s' α β => lnK_coef R j s s' α β) ?_ fun R _ => by positivity
  refine (led_cs hb X).add ((dif_cs h hF).mono fun R hR => ?_) fun R _ => by positivity
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)

/-- The continuum functions with the lead at both ends, at the first end, at the second end. -/
@[expose] def fLL (X : Lie N) (o o' : Option Dir) (R : ℝ) (j : Fin 3) (α β : LieIdx N) (x : Dir → ℝ) : ℝ := f2 X o o' R j α β x

@[expose] def fL (b : ℕ) (X : Lie N) (o : Option Dir) (R : ℝ) (j : Fin 3) (τ : STyp) (α β : LieIdx N) (x : Dir → ℝ) : ℝ :=
  lenT b τ * f2 X o (dirT τ) R j α β x

@[expose] def fR (b : ℕ) (X : Lie N) (o : Option Dir) (R : ℝ) (j : Fin 3) (τ : STyp) (α β : LieIdx N) (x : Dir → ℝ) : ℝ :=
  lenT b τ * f2 X (dirT τ) o R j α β x

theorem fL_size (o : Option Dir) (τ : STyp) (α β : LieIdx N) : HasSizeFun (fun R j => fL b X o R j τ α β) fun R => R⁻¹ ^ 2 :=
  hasSizeFun_const (f2_size X o (dirT τ) α β) _

theorem fR_size (o : Option Dir) (τ : STyp) (α β : LieIdx N) : HasSizeFun (fun R j => fR b X o R j τ α β) fun R => R⁻¹ ^ 2 :=
  hasSizeFun_const (f2_size X (dirT τ) o α β) _

/-- The line minus a kernel with the coefficients of the continuum line. -/
theorem lnK_sub (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) {P : ℝ → TKer N JSite JSite} {Sz : ℝ → ℝ} (hS : ∀ R, 2 ≤ R → R⁻¹ ^ 4 ≤ Sz R)
    (hP : ∀ R (j : Fin 3) s s' α β, taylorCoeff j (fun t => (P R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) = led b X R j s s' α β) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (fun R => lnK b X ι dR F R - P R) Sz := by
  refine hasSize_of_cs (Λ := dif b X ι dR F) (fun R _ j s s' α β => ?_) ((dif_cs h hF).mono hS) fun R hR => (by positivity : (0 : ℝ) ≤ R⁻¹ ^ 4).trans (hS R hR)
  rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_sub, lnK_coef, hP, add_sub_cancel_left]

theorem lnK_lead2 (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
    (fun R => lnK b X ι dR F R - lineLead2 b X (fLL X) R) fun R => R⁻¹ ^ 2 * R⁻¹ ^ 2 :=
  lnK_sub h hF (fun R _ => le_of_eq (by ring)) fun R j s s' α β =>
    poly_coef (fun R j s s' α β => f2 X (sDir s) (sDir s') R j α β (jd b s s')) (fun s s' => sLen b s * sLen b s') R j s s' α β

theorem inv4_le {R : ℝ} (hR : 2 ≤ R) : R⁻¹ ^ 4 ≤ R⁻¹ ^ 2 * R⁻¹ := by
  rw [← pow_succ]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)

theorem lnK_lead (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
    (fun R => lnK b X ι dR F R - lineLead b X (fL b X) R) fun R => R⁻¹ ^ 2 * R⁻¹ :=
  lnK_sub h hF (fun R hR => inv4_le hR) fun R j s s' α β => by
    refine (poly_coef (fun R j s s' α β => fL b X (sDir s) R j (sType b s') α β (jd b s s')) (fun s _ => sLen b s) R j s s' α β).trans ?_
    unfold fL led
    rw [lenT_eq, dirT_eq]; ring

theorem lnK_leadR (h : RetOk b ι dR rT) (hF : LineOk b X ι dR F) : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
    (fun R => lnK b X ι dR F R - lineLeadR b X (fR b X) R) fun R => R⁻¹ ^ 2 * R⁻¹ :=
  lnK_sub h hF (fun R hR => inv4_le hR) fun R j s s' α β => by
    refine (poly_coef (fun R j s s' α β => fR b X (sDir s') R j (sType b s) α β (jd b s s')) (fun _ s' => sLen b s') R j s s' α β).trans ?_
    unfold fR led
    rw [lenT_eq, dirT_eq]; ring

/-- **The values of the line at the retained links.** -/
theorem lnK_val (h : RetOk b ι dR rT) {R : ℝ} (hR : 4 ≤ R) (n : Fin 3) (e e' : Link ℤ) : lnK b X ι dR F R n (.inl (ι e)) (.inl (ι e')) = F R n e e' := by
  conv_rhs => rw [eq_frameK X dR dR (F R)]
  unfold lnK
  rw [frameK_apply, frameK_apply, h.pos, h.pos]
  refine Finset.sum_congr rfl fun k hk => congrArg _ ?_
  have hk3 : (n : ℕ) - k < 3 := by omega
  funext α β
  refine (dif_pos hk3).trans ?_
  rw [dif_ret h hR, add_sub_cancel]
  rfl

end YMFlow.M3.Proofs.Ends
