module

public import YMFlow.M2.Proofs.OnEvent.Exact
public import YMFlow.Lib.Taylor.Taylor11

/-!
# OnEvent: the Taylor expansion of iterated directional derivatives, and the operators `D_v` in terms of the
derivatives of `ℒ` (09:336-343)

`tC k h x` is the coefficient of `s^k` of `h(sx)`. The derivatives of the functions `tC k h` are the Taylor
coefficients of the derivatives of `h`; `dop L ℓ` is the universal polynomial with
`D_{v_l}⋯D_{v_1}1 = dop L (the derivatives of ℒ)`, for at most three directions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset
open scoped Nat

section Dir

variable {E E' ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {v : ι → E}

/-- The chain rule of an affine map. -/
theorem itD_comp_affine (T : E →L[ℝ] E') (a : E') {h : E' → ℝ} {x : E} (L : List ι)
    (hh : ContDiffAt ℝ L.length h (a + T x)) :
    itD v (fun y => h (a + T y)) L x = itD (fun i => T (v i)) h L (a + T x) := by
  have hT : ∀ y, HasFDerivAt (fun y => a + T y) T y := fun y => T.hasFDerivAt.const_add a
  suffices H : ∀ L' : List ι, L'.length ≤ L.length → itD v (fun y => h (a + T y)) L' =ᶠ[nhds x]
      fun y => itD (fun i => T (v i)) h L' (a + T y) from (H L le_rfl).self_of_nhds
  intro L'
  induction L' with
  | nil => exact fun _ => .rfl
  | cons b L' ih =>
    intro hl
    rw [List.length_cons] at hl
    have f1 := (hh.of_le (m := ((1 + L'.length : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)).eventually (natCast_ne_inf _)
    filter_upwards [(ih (by omega)).eventuallyEq_nhds, (hT x).continuousAt.eventually f1] with y hy hf'
    have df := (contDiffAt_itD (v := fun i => T (v i)) L' hf').differentiableAt (by simp)
    simp only [itD, hy.fderiv_eq]
    have hc := (df.hasFDerivAt.comp y (hT y)).fderiv
    simp only [Function.comp_def] at hc
    rw [hc]
    rfl

theorem itD_smul_dir (c : ℝ) (h : E → ℝ) (L : List ι) :
    ∀ x, ContDiffAt ℝ L.length h x → itD (fun i => c • v i) h L x = c ^ L.length * itD v h L x := by
  induction L with
  | nil => intro x _; simp [itD]
  | cons b L ih =>
    intro x hx
    rw [List.length_cons] at hx
    have f1 := (hx.of_le (m := ((1 + L.length : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)).eventually (natCast_ne_inf _)
    have e : itD (fun i => c • v i) h L =ᶠ[nhds x] fun y => c ^ L.length * itD v h L y := by
      filter_upwards [f1] with y hy
      exact ih y (hy.of_le (by norm_cast; omega))
    have df := (contDiffAt_itD (v := v) L f1.self_of_nhds).differentiableAt (by simp)
    simp only [itD, e.fderiv_eq, fderiv_const_mul df, _root_.smul_apply, smul_eq_mul, map_smul, List.length_cons]
    ring

theorem itD_eq_zero {f : E → ℝ} {L : List ι} (h : ∃ b ∈ L, v b = 0) : itD v f L = fun _ => 0 := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    funext x
    by_cases hb : v b = 0
    · simp only [itD, hb, map_zero]
    · have : ∃ b ∈ L, v b = 0 := by
        obtain ⟨a, ha, h0⟩ := h
        rcases List.mem_cons.1 ha with rfl | ha
        · exact absurd h0 hb
        · exact ⟨a, ha, h0⟩
      simp only [itD, ih this, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

theorem itD_map (g : κ → ι) (f : E → ℝ) (L : List κ) : itD v f (L.map g) = itD (fun k => v (g k)) f L := by
  induction L with
  | nil => rfl
  | cons b L ih => funext x; simp only [itD, List.map_cons, ih]

theorem itD_congr_dir {v' : ι → E} (f : E → ℝ) {L : List ι} (h : ∀ b ∈ L, v b = v' b) :
    itD v f L = itD v' f L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    funext x
    simp only [itD, ih fun a ha => h a (List.mem_cons_of_mem _ ha), h b List.mem_cons_self]

/-- The scaling of the argument. -/
theorem itD_scale (s : ℝ) {h : E → ℝ} {x : E} (L : List ι) (hh : ContDiffAt ℝ L.length h (s • x)) :
    itD v (fun y => h (s • y)) L x = s ^ L.length * itD v h L (s • x) := by
  have e := itD_comp_affine (v := v) (s • ContinuousLinearMap.id ℝ E) 0 (h := h) (x := x) L (by simpa using hh)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, zero_add] at e
  rw [e, itD_smul_dir s h L _ hh]

/-! ## Taylor coefficients -/

/-- The coefficient of `s^k` of `h(sx)`. -/
def tC (k : ℕ) (h : E → ℝ) (x : E) : ℝ := taylorCoeff k fun s => h (s • x)

theorem tC_zero (h : E → ℝ) (x : E) : tC 0 h x = h 0 := by simp [tC, taylorCoeff]

theorem hasFDerivAt_tC {h : E → ℝ} {k : ℕ} (hh : ContDiffAt ℝ (k + 1) h 0) (x : E) :
    DifferentiableAt ℝ (tC (k + 1) h) x ∧
      ∀ w, fderiv ℝ (tC (k + 1) h) x w = tC k (fun y => fderiv ℝ h y w) x := by
  have h1 := YMFlow.Lib.Taylor.hasFDerivAt_taylorCoeff hh x (ContinuousLinearMap.id ℝ E)
  have h2 : HasFDerivAt (tC (k + 1) h)
      ((k ! : ℝ)⁻¹ • YMFlow.Lib.Taylor.slotL h k x (ContinuousLinearMap.id ℝ E)) x := by
    have hs : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const x
    have h3 := HasFDerivAt.comp x (by rw [sub_self]; exact h1) hs
    refine h3.congr_fderiv (by ext; rfl) |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [tC, Function.comp_def, ContinuousLinearMap.coe_id', id_eq, add_sub_cancel]
  refine ⟨h2.differentiableAt, fun w => ?_⟩
  rw [h2.fderiv, _root_.smul_apply, YMFlow.Lib.Taylor.slotL_apply, tC, taylorCoeff,
    YMFlow.Lib.Taylor.iteratedDeriv_grad_ray (by rwa [zero_smul]), zero_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

abbrev Sm0 (h : E → ℝ) : Prop := ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h 0

theorem Sm0.nat {h : E → ℝ} (hh : Sm0 h) (n : ℕ) : ContDiffAt ℝ (n : WithTop ℕ∞) h 0 :=
  hh.of_le (by exact_mod_cast le_top)

theorem Sm0.itD {h : E → ℝ} (hh : Sm0 h) (L : List ι) : Sm0 (itD v h L) :=
  contDiffAt_infty.2 fun _ => contDiffAt_itD L (hh.nat _)

/-- **The derivatives of the Taylor coefficients.** -/
theorem itD_tC {h : E → ℝ} (hh : Sm0 h) (L : List ι) : ∀ k, itD v (tC (k + L.length) h) L = tC k (itD v h L) := by
  induction L with
  | nil => intro k; rfl
  | cons b L ih =>
    intro k
    funext x
    have e := ih (k + 1)
    rw [show k + 1 + L.length = k + (b :: L).length by rw [List.length_cons]; ring] at e
    simp only [itD, e]
    exact (hasFDerivAt_tC (by exact_mod_cast (hh.itD L).nat (k + 1)) x).2 (v b)

theorem itD_tC_lt {h : E → ℝ} (hh : Sm0 h) (L : List ι) : ∀ k < L.length, itD v (tC k h) L = fun _ => 0 := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons b L ih =>
    intro k hk
    rw [List.length_cons] at hk
    funext x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
    · simp only [itD, ih k h1, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]
    · subst h1
      have e := itD_tC (v := v) hh L 0
      rw [zero_add] at e
      have e2 : tC 0 (itD v h L) = fun _ => itD v h L 0 := funext fun y => tC_zero _ y
      simp only [itD, e, e2, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

/-- The Taylor remainder along a ray. -/
theorem abs_taylor_ray_le {g : E → ℝ} {r M : ℝ} (K : ℕ)
    (hg : ∀ y : E, ‖y‖ < r → ContDiffAt ℝ (K + 1 : ℕ) g y ∧ ‖iteratedFDeriv ℝ (K + 1) g y‖ ≤ M)
    (x : E) {s : ℝ} (hs : 0 < s) (hsx : s * ‖x‖ < r) :
    |g (s • x) - ∑ k ∈ range (K + 1), s ^ k * tC k g x| ≤ M * (s ^ (K + 1) * ‖x‖ ^ (K + 1)) := by
  have hin : ∀ σ ∈ Set.Icc (0 : ℝ) s, ‖σ • x‖ < r := fun σ hσ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)) hsx
  set ph : ℝ → ℝ := fun t => g (t • x) with hph
  have huI : Set.uIcc (0 : ℝ) s = Set.Icc 0 s := Set.uIcc_of_le hs.le
  have hat : ∀ t ∈ Set.uIcc (0 : ℝ) s, ContDiffAt ℝ (K + 1 : ℕ) ph t := fun t ht =>
    ContDiffAt.comp t (hg _ (hin t (huI ▸ ht))).1 (contDiffAt_id.smul contDiffAt_const)
  have hon : ContDiffOn ℝ (K + 1) ph (Set.uIcc 0 s) := fun t ht => by exact_mod_cast (hat t ht).contDiffWithinAt
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hs.ne hon
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) s) := by rw [huI]; exact uniqueDiffOn_Icc hs
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) s := Set.left_mem_uIcc
  have htay : taylorWithinEval ph K (Set.uIcc 0 s) 0 s = ∑ k ∈ range (K + 1), s ^ k * tC k g x := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ K + 1 := by have := Finset.mem_range.1 hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hat 0 h0).of_le (by exact_mod_cast hk')) h0, sub_zero, smul_eq_mul,
      tC, taylorCoeff]
    ring
  have hx'I : x' ∈ Set.Icc (0 : ℝ) s := huI ▸ Set.uIoo_subset_uIcc_self hx'
  obtain ⟨hc, hb⟩ := hg _ (hin x' hx'I)
  change |ph s - _| ≤ _
  rw [← htay, hrem, YMFlow.Lib.Taylor.iteratedDeriv_ray hc, sub_zero, abs_div, abs_mul,
    abs_of_nonneg (pow_nonneg hs.le _), abs_of_pos (by positivity : (0 : ℝ) < ((K + 1)! : ℝ))]
  have h1 := (YMFlow.Lib.Taylor.abs_iteratedFDeriv_diag_le g (K + 1) (x' • x) x).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 : (1 : ℝ) ≤ ((K + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  refine (div_le_self (by positivity) h2).trans ?_
  calc _ ≤ M * ‖x‖ ^ (K + 1) * s ^ (K + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem abs_tC_le {g : E → ℝ} {k : ℕ} {M : ℝ} (hg : ContDiffAt ℝ (k : WithTop ℕ∞) g 0)
    (hM : ‖iteratedFDeriv ℝ k g 0‖ ≤ M) (x : E) : |tC k g x| ≤ M * ‖x‖ ^ k := by
  rw [tC, YMFlow.Lib.Taylor.taylorCoeff_ray hg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ))]
  have h2 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  exact (div_le_self (abs_nonneg _) h2).trans ((YMFlow.Lib.Taylor.abs_iteratedFDeriv_diag_le g k 0 x).trans
    (mul_le_mul_of_nonneg_right hM (by positivity)))

end Dir

/-! ## The universal polynomials -/

/-- `D_{v_l}⋯D_{v_1}1` in terms of the derivatives of `ℒ`. -/
def dop {R ι : Type*} [CommRing R] (ℓ : List ι → R) : List ι → R
  | [] => 1
  | [a] => -ℓ [a]
  | [b, a] => -ℓ [b, a] + ℓ [a] * ℓ [b]
  | [c, b, a] => -ℓ [c, b, a] + ℓ [c, a] * ℓ [b] + ℓ [a] * ℓ [c, b] + ℓ [b, a] * ℓ [c] - ℓ [a] * ℓ [b] * ℓ [c]
  | _ => 0

theorem map_dop {R S ι : Type*} [CommRing R] [CommRing S] (g : R →+* S) (ℓ : List ι → R) (L : List ι) :
    g (dop ℓ L) = dop (fun L' => g (ℓ L')) L := by
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨d, L⟩⟩⟩⟩ <;> simp [dop]

section Ops

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The iterated derivatives of `ℒ` in the first variable. -/
def pdL (ℒ : E × M → ℝ) (v : ι → E) : List ι → E × M → ℝ
  | [] => ℒ
  | b :: L => pdv (v b) (pdL ℒ v L)

theorem cInf_pdL {ℒ : E × M → ℝ} (h : CInf ℒ) (v : ι → E) (L : List ι) : CInf (pdL ℒ v L) := by
  induction L with
  | nil => exact h
  | cons b L ih => exact ih.pdv _

theorem pdL_eq {ℒ : E × M → ℝ} (h : CInf ℒ) (v : ι → E) (z : M) (L : List ι) :
    ∀ B, pdL ℒ v L (B, z) = itD v (fun B => ℒ (B, z)) L B := by
  induction L with
  | nil => intro B; rfl
  | cons b L ih =>
    intro B
    have d : DifferentiableAt ℝ (pdL ℒ v L) (B, z) := ((cInf_pdL h v L).differentiable (by simp)).differentiableAt
    have hz : HasFDerivAt (fun B : E => (B, z)) ((ContinuousLinearMap.id ℝ E).prod 0) B :=
      (hasFDerivAt_id B).prodMk (hasFDerivAt_const z B)
    have hc := (HasFDerivAt.comp B (g := pdL ℒ v L) (f := fun B : E => (B, z)) d.hasFDerivAt hz).fderiv
    simp only [itD, ← funext ih]
    simp only [Function.comp_def] at hc
    rw [hc]
    rfl

theorem DLx_eq_dop {ℒ : E × M → ℝ} (h : CInf ℒ) (v : ι → E) (z : E × M) (L : List ι) (hL : L.length ≤ 3) :
    DLx ℒ v L z = dop (fun L' => pdL ℒ v L' z) L := by
  have d : ∀ L, HasFDerivAt (pdL ℒ v L) (fderiv ℝ (pdL ℒ v L) z) z := fun L =>
    ((cInf_pdL h v L).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e1 : ∀ a, DLx ℒ v [a] = fun z => -pdL ℒ v [a] z := fun a => by
    funext z; simp [DLx, DDv, pdL, pdv]
  have e2 : ∀ a b, DLx ℒ v [b, a] = fun z => -pdL ℒ v [b, a] z + pdL ℒ v [a] z * pdL ℒ v [b] z := fun a b => by
    have : DLx ℒ v [b, a] = DDv ℒ (v b) (DLx ℒ v [a]) := rfl
    rw [this, e1]
    funext z
    have d : HasFDerivAt (pdL ℒ v [a]) (fderiv ℝ (pdL ℒ v [a]) z) z :=
      ((cInf_pdL h v [a]).differentiable (by simp)).differentiableAt.hasFDerivAt
    simp only [DDv, pdv, d.fun_neg.fderiv, _root_.neg_apply]
    change -pdL ℒ v [b, a] z - -pdL ℒ v [a] z * pdL ℒ v [b] z = _
    ring
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · rfl
  · rw [e1]; rfl
  · rw [e2]; rfl
  · have : DLx ℒ v [c, b, a] = DDv ℒ (v c) (DLx ℒ v [b, a]) := rfl
    rw [this, e2]
    have hd := ((d [b, a]).fun_neg.fun_add ((d [a]).fun_mul (d [b]))).fderiv
    simp only [DDv, pdv, hd, _root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, dop]
    change -pdL ℒ v [c, b, a] z + (pdL ℒ v [a] z * pdL ℒ v [c, b] z + pdL ℒ v [b] z * pdL ℒ v [c, a] z) -
      (-pdL ℒ v [b, a] z + pdL ℒ v [a] z * pdL ℒ v [b] z) * pdL ℒ v [c] z = _
    ring
  · simp only [List.length_cons] at hL; omega

end Ops

/-! ## Values close to a truncated series -/

/-- `x = Σ_{k≤n} s^k f_k + O(s^{n+1})` with constants `P`. -/
def Ap (s : ℝ) (n : ℕ) (P x : ℝ) (f : PowerSeries ℝ) : Prop :=
  (∀ k ≤ n, |PowerSeries.coeff k f| ≤ P) ∧ |x - evn s n f| ≤ P * s ^ (n + 1)

theorem Ap.mono {s : ℝ} (hs : 0 ≤ s) {n : ℕ} {P Q x : ℝ} {f : PowerSeries ℝ} (h : Ap s n P x f) (hPQ : P ≤ Q) :
    Ap s n Q x f :=
  ⟨fun k hk => (h.1 k hk).trans hPQ, h.2.trans (mul_le_mul_of_nonneg_right hPQ (by positivity))⟩

theorem Ap.neg {s : ℝ} {n : ℕ} {P x : ℝ} {f : PowerSeries ℝ} (h : Ap s n P x f) : Ap s n P (-x) (-f) := by
  refine ⟨fun k hk => by rw [map_neg, abs_neg]; exact h.1 k hk, ?_⟩
  rw [evn_neg, ← neg_sub', abs_neg]
  exact h.2

theorem Ap.add {s : ℝ} {n : ℕ} {P Q x y : ℝ} {f g : PowerSeries ℝ} (h : Ap s n P x f) (h' : Ap s n Q y g) :
    Ap s n (P + Q) (x + y) (f + g) := by
  refine ⟨fun k hk => by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (h.1 k hk) (h'.1 k hk)), ?_⟩
  rw [evn_add, show x + y - (evn s n f + evn s n g) = (x - evn s n f) + (y - evn s n g) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.2 h'.2)

theorem Ap.mul {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {n : ℕ} {P Q x y : ℝ} {f g : PowerSeries ℝ} (h : Ap s n P x f)
    (h' : Ap s n Q y g) : Ap s n (4 * ((n : ℝ) + 1) ^ 2 * (P * Q)) (x * y) (f * g) := by
  have hP : 0 ≤ P := (abs_nonneg _).trans (h.1 0 (Nat.zero_le _))
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (h'.1 0 (Nat.zero_le _))
  have hp : s ^ (n + 1) ≤ 1 := pow_le_one₀ hs hs1
  have hp0 : 0 ≤ s ^ (n + 1) := pow_nonneg hs _
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hn2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hPQ : 0 ≤ P * Q := mul_nonneg hP hQ
  have hf : |evn s n f| ≤ ((n : ℝ) + 1) * P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ P fun k hk => ?_).trans (by simp))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    have := h.1 k (by have := mem_range.1 hk; omega)
    exact (mul_le_mul (pow_le_one₀ hs hs1) this (abs_nonneg _) zero_le_one).trans (one_mul P).le
  have hg : |evn s n g| ≤ ((n : ℝ) + 1) * Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ Q fun k hk => ?_).trans (by simp))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    have := h'.1 k (by have := mem_range.1 hk; omega)
    exact (mul_le_mul (pow_le_one₀ hs hs1) this (abs_nonneg _) zero_le_one).trans (one_mul Q).le
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun z hz => ?_).trans ?_)
    · have := mem_antidiagonal.1 hz
      rw [abs_mul]
      exact mul_le_mul (h.1 _ (by omega)) (h'.1 _ (by omega)) (abs_nonneg _) hP
    · rw [Nat.card_antidiagonal, nsmul_eq_mul]
      have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      exact mul_le_mul_of_nonneg_right (by nlinarith) hPQ
  · have e : x * y - evn s n (f * g) = (x - evn s n f) * (y - evn s n g) + evn s n f * (y - evn s n g) +
        (x - evn s n f) * evn s n g - (evn s n (f * g) - evn s n f * evn s n g) := by ring
    have h1 : |(x - evn s n f) * (y - evn s n g)| ≤ P * Q * s ^ (n + 1) := by
      rw [abs_mul]
      refine (mul_le_mul h.2 h'.2 (abs_nonneg _) (by positivity)).trans ?_
      calc _ = P * Q * s ^ (n + 1) * s ^ (n + 1) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
    have h2 : |evn s n f * (y - evn s n g)| ≤ ((n : ℝ) + 1) * P * (Q * s ^ (n + 1)) := by
      rw [abs_mul]; exact mul_le_mul hf h'.2 (abs_nonneg _) (by positivity)
    have h3 : |(x - evn s n f) * evn s n g| ≤ P * s ^ (n + 1) * (((n : ℝ) + 1) * Q) := by
      rw [abs_mul]; exact mul_le_mul h.2 hg (abs_nonneg _) (by positivity)
    have h4 := abs_evn_mul_le hs hs1 n h.1 h'.1
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3)) h4).trans ?_)
    have : 0 ≤ P * Q * s ^ (n + 1) := by positivity
    nlinarith

/-- The polynomials `dop` of values close to truncated series. -/
theorem Ap.dop {ι : Type*} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {n : ℕ} {P : ℝ} (hP : 1 ≤ P) {ℓ : List ι → ℝ}
    {F : List ι → PowerSeries ℝ} (L : List ι) (hL : L.length ≤ 3)
    (h : ∀ L', L' ≠ [] → L'.length ≤ 3 → Ap s n P (ℓ L') (F L')) :
    Ap s n (30 * ((n : ℝ) + 1) ^ 4 * P ^ 3) (OnEvent.dop ℓ L) (OnEvent.dop F L) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  set m : ℝ := (n : ℝ) + 1
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have m2 : 1 ≤ m ^ 2 := one_le_pow₀ hn
  have m4 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have p2 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  have p1 : P ≤ P ^ 2 := by nlinarith
  have hmp : P ^ 3 ≤ m ^ 4 * P ^ 3 := le_mul_of_one_le_left (by positivity) (m2.trans m4)
  have hmp2 : m ^ 2 * P ^ 2 ≤ m ^ 4 * P ^ 3 := mul_le_mul m4 p2 (by positivity) (by positivity)
  have hp0 : 0 ≤ s ^ (n + 1) := pow_nonneg hs _
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · refine ⟨fun k hk => ?_, ?_⟩
    · simp only [OnEvent.dop, PowerSeries.coeff_one]
      split_ifs <;> simp <;> nlinarith
    · have e : evn s n 1 = 1 := by simp [evn, PowerSeries.coeff_one]
      simp only [OnEvent.dop, e, sub_self, abs_zero]
      positivity
  · exact (h [c] (by simp) (by simp)).neg.mono hs (by nlinarith)
  · refine ((h [c, b] (by simp) (by simp)).neg.add ((h [b] (by simp) (by simp)).mul hs hs1
      (h [c] (by simp) (by simp)))).mono hs ?_
    nlinarith
  · have w := (((((h [c, b, a] (by simp) (by simp)).neg.add ((h [c, a] (by simp) (by simp)).mul hs hs1
      (h [b] (by simp) (by simp)))).add ((h [a] (by simp) (by simp)).mul hs hs1 (h [c, b] (by simp) (by simp)))).add
      ((h [b, a] (by simp) (by simp)).mul hs hs1 (h [c] (by simp) (by simp)))).add
      (((h [a] (by simp) (by simp)).mul hs hs1 (h [b] (by simp) (by simp))).mul hs hs1
        (h [c] (by simp) (by simp))).neg)
    simp only [← sub_eq_add_neg] at w
    refine Ap.mono hs (by simpa only [OnEvent.dop, sub_eq_add_neg] using w) ?_
    have e : 4 * m ^ 2 * (4 * m ^ 2 * (P * P) * P) = 16 * (m ^ 4 * P ^ 3) := by ring
    nlinarith
  · simp only [List.length_cons] at hL; omega

/-- **The operators of the formal averages.** -/
theorem Dl_eq_dop {A R ι : Type*} [CommRing A] [Algebra ℝ A] [CommRing R] [Algebra ℝ R] (F : FormalData A R ι)
    (Λ : List ι → PowerSeries A) (h1 : ∀ a, Λ [a] = F.Ls a)
    (h2 : ∀ b L, L ≠ [] → Λ (b :: L) = YMFlow.Lib.Series.liftS (F.dA b) (Λ L)) (L : List ι) (hL : L.length ≤ 3) :
    F.Dl L = dop Λ L := by
  have e1 : ∀ a, F.Dl [a] = -Λ [a] := fun a => by
    simp only [FormalData.Dl, FormalData.Dd, h1, one_mul]
    rw [Derivation.map_one_eq_zero, zero_sub]
  have e2 : ∀ a b, F.Dl [b, a] = -Λ [b, a] + Λ [a] * Λ [b] := fun a b => by
    rw [show F.Dl [b, a] = F.Dd b (F.Dl [a]) from rfl, e1, FormalData.Dd, map_neg, ← h2 b [a] (by simp), ← h1]
    ring
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · rfl
  · exact e1 c
  · exact e2 b c
  · rw [show F.Dl [c, b, a] = F.Dd c (F.Dl [b, a]) from rfl, e2, FormalData.Dd, map_add, map_neg,
      Derivation.leibniz, ← h2 c [b, a] (by simp), ← h2 c [a] (by simp), ← h2 c [b] (by simp), ← h1, dop]
    simp only [smul_eq_mul]
    ring
  · simp only [List.length_cons] at hL; omega

end YMFlow.M2.Proofs.OnEvent
