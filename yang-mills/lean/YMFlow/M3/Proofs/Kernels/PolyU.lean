module

public import YMFlow.M3.Proofs.Kernels.LatSite
public import YMFlow.M3.Proofs.Kernels.ClConv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# l.kernels, helper: uniqueness of the polynomial corrections

A polynomial which tends to `0` along the ray `d + ℕe_2` from every point of a coset vanishes on `ℝ⁴`; a polynomial
which is `O(log)` on a coset is constant.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace YMFlow.M3.Proofs.Kernels

/-- Invariance of a set of displacements under `ℤ⁴`. -/
def LatInv (L : Set (Dir → ℝ)) : Prop := L.Nonempty ∧ ∀ d ∈ L, ∀ z : Pt ℤ, d + ptR z ∈ L

/-- A polynomial vanishing on a coset of `ℤ⁴` vanishes. -/
lemma IsPoly.eq_zero_of_coset {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) {L : Set (Dir → ℝ)} (hL : LatInv L)
    (h0 : ∀ d ∈ L, h d = 0) (x : Dir → ℝ) : h x = 0 := by
  obtain ⟨m, hm⟩ := hh
  obtain ⟨d0, hd0⟩ := hL.1
  have key : ∀ S : Finset Dir, ∀ x : Dir → ℝ, (∀ a ∉ S, ∃ z : ℤ, x a = d0 a + z) → h x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      choose z hz using fun a => hx a (Finset.notMem_empty a)
      have e : x = d0 + ptR z := funext hz
      rw [e]
      exact h0 _ (hL.2 d0 hd0 z)
    | insert a S _ ih =>
      intro x hx
      obtain ⟨P, _, hP⟩ := hm a x
      have hz : ∀ n : ℕ, P.eval (((d0 a + n : ℝ)) : ℂ) = 0 := fun n => by
        rw [← hP]
        refine ih _ fun b hb => ?_
        by_cases hba : b = a
        · subst hba; exact ⟨n, by simp⟩
        · rw [Function.update_of_ne hba]
          exact hx b (by simp [hba, hb])
      have hP0 : P = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono (s := Set.range fun n : ℕ => (((d0 a + n : ℝ)) : ℂ))
          ?_ (Set.infinite_range_of_injective fun n n' hn => ?_))
        · rintro _ ⟨n, rfl⟩; exact hz n
        · have := Complex.ofReal_injective hn
          simpa using this
      have := hP (x a)
      rw [Function.update_eq_self, hP0] at this
      simpa using this
  exact key Finset.univ x fun a ha => absurd (Finset.mem_univ a) ha

/-- The ray `d + ne_2`. -/
def rayD (d : Dir → ℝ) (n : ℕ) : Dir → ℝ := Function.update d 2 (d 2 + n)

lemma rayD_mem {L : Set (Dir → ℝ)} (hL : LatInv L) {d : Dir → ℝ} (hd : d ∈ L) (n : ℕ) : rayD d n ∈ L := by
  have e : rayD d n = d + ptR (Pi.single 2 (n : ℤ)) := by
    funext a
    by_cases h : a = 2
    · subst h; simp [rayD, ptR]
    · simp [rayD, ptR, h]
  rw [e]; exact hL.2 d hd _

/-- A polynomial tending to `0` along the rays vanishes. -/
lemma IsPoly.eq_zero_of_ray {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) {L : Set (Dir → ℝ)} (hL : LatInv L)
    (h0 : ∀ d ∈ L, Tendsto (fun n => h (rayD d n)) atTop (𝓝 0)) (x : Dir → ℝ) : h x = 0 := by
  obtain ⟨m, hm⟩ := hh
  exact IsPoly.eq_zero_of_coset ⟨m, hm⟩ hL (fun d hd => hm.eq_zero_of_tendsto 2 d (h0 d hd)) x

lemma latInv_coset {S S' T T' : Type} (Ls : LatSite S T) (Ls' : LatSite S' T') (τ : T) (τ' : T') :
    LatInv (coset Ls Ls' τ τ') := by
  refine ⟨⟨_, ⟨0, rfl⟩⟩, ?_⟩
  rintro _ ⟨z, rfl⟩ z'
  refine ⟨z + z', ?_⟩
  simp only [uY, Lib.Misc.ptR_add]
  abel

/-- A one-variable polynomial tending to `0` along `t₀ + ℕ` vanishes. -/
lemma poly_eq_zero_of_seq {Q : ℂ[X]} {t0 : ℝ} (h : Tendsto (fun n : ℕ => Q.eval (((t0 + n : ℝ)) : ℂ)) atTop (𝓝 0)) :
    Q = 0 := by
  have hn : Tendsto (fun n : ℕ => ‖(((t0 + n : ℝ)) : ℂ)‖) atTop atTop := by
    simp only [Complex.norm_real]
    exact tendsto_norm_atTop_atTop.comp (tendsto_atTop_add_const_left _ t0 tendsto_natCast_atTop_atTop)
  rcases lt_or_ge 0 Q.degree with hd | hd
  · exact absurd (Q.tendsto_norm_atTop hd hn) (not_tendsto_atTop_of_tendsto_nhds h.norm)
  · rw [Polynomial.eq_C_of_degree_le_zero hd] at h ⊢
    simp only [Polynomial.eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, Polynomial.C_0]

/-- A polynomial with `|P(t_0 + n)| ≤ C log(A + n)` is constant. -/
lemma const_of_log {P : ℂ[X]} {t0 : ℝ} {C A : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ‖P.eval (((t0 + n : ℝ)) : ℂ)‖ ≤ C * Real.log (A + n)) (s t : ℂ) :
    P.eval s = P.eval t := by
  have hlog : Tendsto (fun n : ℕ => C * Real.log (A + n) / |t0 + n|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hA : Tendsto (fun n : ℕ => A + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ A tendsto_natCast_atTop_atTop
    have h2 := h1.comp hA
    have h3 : Tendsto (fun n : ℕ => (A + n) / |t0 + n|) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ => t0 + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ t0 tendsto_natCast_atTop_atTop
      have h4 : Tendsto (fun n : ℕ => 1 + (A - t0) * (t0 + (n : ℝ))⁻¹) atTop (𝓝 (1 + (A - t0) * 0)) :=
        (((tendsto_inv_atTop_zero.comp ht).const_mul _).const_add _)
      rw [mul_zero, add_zero] at h4
      refine h4.congr' ?_
      filter_upwards [ht.eventually_gt_atTop 0] with n hn
      rw [abs_of_pos hn]
      field_simp
      ring
    have h5 := (h2.mul h3).const_mul C
    rw [zero_mul, mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    field_simp
  have hinv : Tendsto (fun n : ℕ => ‖P.coeff 0‖ / |t0 + n|) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_left _ t0 tendsto_natCast_atTop_atTop)
  have hQ : P.divX = 0 := by
    refine poly_eq_zero_of_seq (t0 := t0) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum := hlog.add hinv
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hsum
    have ht : Tendsto (fun n : ℕ => t0 + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ t0 tendsto_natCast_atTop_atTop
    filter_upwards [h, ht.eventually_gt_atTop 0] with n hn hpos
    have e := congrArg (Polynomial.eval (((t0 + n : ℝ)) : ℂ)) (Polynomial.divX_mul_X_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at e
    have hp' : 0 < |t0 + n| := abs_pos.2 hpos.ne'
    rw [← add_div, le_div_iff₀ hp']
    calc ‖P.divX.eval (((t0 + n : ℝ)) : ℂ)‖ * |t0 + n| = ‖P.divX.eval (((t0 + n : ℝ)) : ℂ) * (((t0 + n : ℝ)) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖P.eval (((t0 + n : ℝ)) : ℂ) - P.coeff 0‖ := by rw [← e, add_sub_cancel_right]
      _ ≤ ‖P.eval (((t0 + n : ℝ)) : ℂ)‖ + ‖P.coeff 0‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  rw [Polynomial.divX_eq_zero_iff.1 hQ, Polynomial.eval_C, Polynomial.eval_C]

/-- **A polynomial which is `O(log)` on a coset is constant.** -/
lemma IsPoly.const_of_log {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) {L : Set (Dir → ℝ)} (hL : LatInv L) {C r : ℝ}
    (hb : ∀ d ∈ L, r ≤ ‖d‖ → ‖h d‖ ≤ C * Lg d) (x y : Dir → ℝ) : h x = h y := by
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hb' : ∀ d ∈ L, r ≤ ‖d‖ → ‖h d‖ ≤ max C 0 * Lg d := fun d hd hr =>
    (hb d hd hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Lg_pos d).le)
  obtain ⟨d0, hd0⟩ := hL.1
  have hupd : ∀ (d : Dir → ℝ) (a : Dir) (z : ℤ), Function.update d a (d a + z) = d + ptR (Pi.single a z) := by
    intro d a z
    funext b
    by_cases h : b = a
    · subst h; simp [ptR]
    · simp [ptR, h]
  have line : ∀ d ∈ L, ∀ a t, h (Function.update d a t) = h d := by
    intro d hd a t
    obtain ⟨m, hm⟩ := hh
    obtain ⟨P, _, hP⟩ := hm a d
    have e : h d = P.eval ((d a : ℝ) : ℂ) := by rw [← hP, Function.update_eq_self]
    rw [hP, e]
    refine Kernels.const_of_log (P := P) (t0 := d a) (C := max C 0) (A := 2 + ‖d‖) ?_ _ _
    have ht : Tendsto (fun n : ℕ => d a + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (max r 0)] with n hn
    rw [← hP]
    have hmem : Function.update d a (d a + n) ∈ L := by
      have := hupd d a (n : ℤ)
      push_cast at this
      rw [this]; exact hL.2 d hd _
    have hge : r ≤ ‖Function.update d a (d a + n)‖ := by
      have := norm_le_pi_norm (Function.update d a (d a + n)) a
      rw [Function.update_self, Real.norm_eq_abs] at this
      exact ((le_max_left _ _).trans hn).trans ((le_abs_self _).trans this)
    refine (hb' _ hmem hge).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC)
    have hle : ‖Function.update d a (d a + (n : ℝ))‖ ≤ ‖d‖ + n := by
      have e := hupd d a (n : ℤ)
      push_cast at e
      rw [e]
      refine (norm_add_le _ _).trans ?_
      gcongr
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun b => ?_
      by_cases hba : b = a
      · subst hba; simp [ptR]
      · simp [ptR, hba]
    linarith
  set L' : Set (Dir → ℝ) := {d | ∃ z : Pt ℤ, d = d0 + ptR z}
  have hL' : LatInv L' := ⟨⟨d0, 0, by rw [Lib.Misc.ptR_zero, add_zero]⟩, by
    rintro _ ⟨z, rfl⟩ z'; exact ⟨z + z', by rw [Lib.Misc.ptR_add, add_assoc]⟩⟩
  have hsub : ∀ d ∈ L', d ∈ L := by rintro _ ⟨z, rfl⟩; exact hL.2 d0 hd0 z
  have key : ∀ S : Finset Dir, ∀ d ∈ L', (∀ a ∉ S, d a = d0 a) → h d = h d0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro d _ hd; rw [show d = d0 from funext fun a => hd a (Finset.notMem_empty a)]
    | insert a S _ ih =>
      rintro _ ⟨z, rfl⟩ hd
      have hm : Function.update (d0 + ptR z) a (d0 a) ∈ L' := by
        refine ⟨Function.update z a 0, ?_⟩
        funext b
        by_cases h : b = a
        · subst h; simp [ptR]
        · simp [ptR, h]
      have h1 := ih _ hm fun b hb => by
        by_cases hba : b = a
        · subst hba; simp
        · rw [Function.update_of_ne hba]; exact hd b (by simp [hba, hb])
      have h2 := line _ (hsub _ ⟨z, rfl⟩) a (d0 a)
      rw [← h2, h1]
  have hz : ∀ x, h x - h d0 = 0 := by
    refine IsPoly.eq_zero_of_coset (h := fun x => h x - h d0) (hh.sub (isPoly_const _)) hL' fun d hd => ?_
    rw [key Finset.univ d hd fun a ha => absurd (Finset.mem_univ a) ha, sub_self]
  rw [sub_eq_zero.1 (hz x), sub_eq_zero.1 (hz y)]

/-! ## Functions of the classes at infinity along the rays -/

lemma le_norm_rayD (d : Dir → ℝ) (n : ℕ) : d 2 + n ≤ ‖rayD d n‖ := by
  have := norm_le_pi_norm (rayD d n) 2
  rw [rayD, Function.update_self, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma tendsto_norm_rayD (d : Dir → ℝ) : Tendsto (fun n => ‖rayD d n‖) atTop atTop :=
  tendsto_atTop_mono (le_norm_rayD d) (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- `‖x‖^sL(x)^m → 0` for `s < 0`. -/
lemma tendsto_wt {s : ℝ} (hs : s < 0) (m : ℕ) {α : Type*} {l : Filter α} {u : α → Dir → ℝ}
    (hu : Tendsto (fun a => ‖u a‖) l atTop) : Tendsto (fun a => wt s m (u a)) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ s * Real.log (2 + x) ^ m) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x ^ m / x ^ (-s)) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_rpow_atTop (s := -s) (m : ℝ) (by linarith)).tendsto_div_nhds_zero
      refine this.congr fun x => ?_
      rw [Real.rpow_natCast]
    have h3 := h2.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have h4 := (h3.const_mul ((2 : ℝ) ^ (-s)))
    rw [mul_zero] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      have : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hl : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
      simp only [Function.comp, id]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith), neg_neg, mul_comm (Real.log (2 + x) ^ m), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 : (2 : ℝ) ^ (-s) * (2 + x) ^ s = ((2 + x) / 2) ^ s := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num)]
        field_simp
      rw [h5]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs.le
  exact h1.comp hu

lemma IsCl.tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs : s < 0) {m : ℕ}
    {f : (Dir → ℝ) → F} (hf : IsCl s m f) {α : Type*} {l : Filter α} {u : α → Dir → ℝ}
    (hu : Tendsto (fun a => ‖u a‖) l atTop) : Tendsto (fun a => f (u a)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.bound0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_wt hs m hu).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hu.eventually_ge_atTop (1 / 4)] with a ha
  exact hC _ ha

/-! ## Uniqueness of the corrections -/

/-- The normalisation of the corrections: a polynomial, zero at `0` for the order two. -/
def Adm (n : ℕ) (h : (Dir → ℝ) → ℂ) : Prop := IsPoly h ∧ (n = 2 → h 0 = 0)

/-- **Uniqueness.** -/
lemma Adm.unique {n : ℕ} (hn : n ≤ 2) {h h' : (Dir → ℝ) → ℂ} (hh : Adm n h) (hh' : Adm n h') {L : Set (Dir → ℝ)}
    (hL : LatInv L) {D : (Dir → ℝ) → ℂ} (hD : IsCl (2 * n - 4) 1 D)
    (he : ∀ d ∈ L, 1 / 4 ≤ ‖d‖ → h d - h' d = D d) (x : Dir → ℝ) : h x = h' x := by
  have hp := hh.1.sub hh'.1
  rcases (by omega : n ≤ 1 ∨ n = 2) with h1 | rfl
  · have hs : (2 * (n : ℝ) - 4) < 0 := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    refine sub_eq_zero.1 (hp.eq_zero_of_ray hL (fun d hd => ?_) x)
    have ht := tendsto_norm_rayD d
    refine (hD.tendsto hs ht).congr' ?_
    filter_upwards [ht.eventually_ge_atTop (1 / 4)] with n hn
    exact (he _ (rayD_mem hL hd n) hn).symm
  · obtain ⟨C, hC⟩ := hD.bound0
    have hc := hp.const_of_log hL (C := C) (r := 1 / 4) (fun d hd hr => by
      rw [he d hd hr]
      refine (hC d hr).trans (le_of_eq ?_)
      rw [wt]; norm_num) x 0
    simp only [hh.2 rfl, hh'.2 rfl, sub_zero] at hc
    exact sub_eq_zero.1 hc

end YMFlow.M3.Proofs.Kernels
