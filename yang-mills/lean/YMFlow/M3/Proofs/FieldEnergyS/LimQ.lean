module

public import YMFlow.M3.Proofs.FieldEnergyS.LineId

/-!
# l.fieldenergy, Part B: the second derivatives of a family of functions on the tori and their limit (B:69-75)

`DFam hL θ E e`: functions `E m` of the fields on the tori whose coefficient of `s²` converges to `e u` along every sequence of
fields which grows at most like `e^{θ|f|}` and converges to `u`, also along subsequences of the tori. Then
`|D²E_m(0)[f,f']| ≤ C e^{-θ(|f|+|f'|)}` for large `m` (`DFam.dec`, by compactness), the second derivatives converge (`DFam.conv`), and
`e u` is the insertion of `u` into the limit (`DFam.e_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## The quadratic part on one torus -/

section One

variable {L : ℕ+} {F : Field (Torus L) (Lie N) → ℝ}

/-- The entries of `D²F(0)`. -/
def D2 (F : Field (Torus L) (Lie N) → ℝ) (ℓ ℓ' : FLabT L N) : ℝ :=
  fderiv ℝ (fderiv ℝ F) 0 (atLink ℓ.1 (lieBasis N ℓ.2)) (atLink ℓ'.1 (lieBasis N ℓ'.2))

theorem tq_eq (hF : ContDiffAt ℝ 2 F 0) (A : Field (Torus L) (Lie N)) :
    taylorCoeff 2 (fun s : ℝ => F (s • A)) = fderiv ℝ (fderiv ℝ F) 0 A A / 2 := by
  have e1 : deriv (fun t : ℝ => t • A) = fun _ => A := by
    funext s; simpa using ((hasDerivAt_id s).smul_const A).deriv
  rw [YMFlow.Lib.Critical.tc_comp_two hF (YMFlow.Lib.Critical.line_smooth A) (zero_smul ℝ A), e1]
  simp

theorem D2_symm (hF : ContDiffAt ℝ 2 F 0) (u v : Field (Torus L) (Lie N)) :
    fderiv ℝ (fderiv ℝ F) 0 u v = fderiv ℝ (fderiv ℝ F) 0 v u :=
  (hF.isSymmSndFDerivAt (by simp)).eq u v

theorem crd_single (e : Link (Torus L)) (α : LieIdx N) (ℓ : FLabT L N) :
    YMFlow.Lib.Critical.crd (atLink e (lieBasis N α)) ℓ = if ℓ = (e, α) then 1 else 0 := by
  obtain ⟨e', α'⟩ := ℓ
  unfold YMFlow.Lib.Critical.crd atLink
  by_cases h : e' = e
  · subst h
    simp only [Pi.single_eq_same, (lieBasis N).inner_eq_ite, Prod.mk.injEq, true_and]
  · have h' : ¬ ((e', α') = (e, α)) := fun h' => h (Prod.ext_iff.1 h').1
    rw [if_neg h']
    simp only [Pi.single_eq_of_ne h, inner_zero_right]

theorem crd_add {R : Type} (A B : Field R (Lie N)) (ℓ : Link R × LieIdx N) : YMFlow.Lib.Critical.crd (A + B) ℓ = YMFlow.Lib.Critical.crd A ℓ + YMFlow.Lib.Critical.crd B ℓ :=
  inner_add_right _ _ _

theorem crd_smul {R : Type} (c : ℝ) (A : Field R (Lie N)) (ℓ : Link R × LieIdx N) : YMFlow.Lib.Critical.crd (c • A) ℓ = c * YMFlow.Lib.Critical.crd A ℓ :=
  real_inner_smul_right _ _ _

/-- The entries from a bound of the quadratic form. -/
theorem D2_le (hF : ContDiffAt ℝ 2 F 0) {w : FLabT L N → ℝ} (hw : ∀ ℓ, 0 < w ℓ) {C : ℝ}
    (h : ∀ A : Field (Torus L) (Lie N), (∀ ℓ, |YMFlow.Lib.Critical.crd A ℓ| ≤ w ℓ) → |fderiv ℝ (fderiv ℝ F) 0 A A| ≤ C) (ℓ ℓ' : FLabT L N) :
    |D2 F ℓ ℓ'| ≤ 3 * C * (w ℓ * w ℓ')⁻¹ := by
  set Q := fderiv ℝ (fderiv ℝ F) 0
  set S : FLabT L N → Field (Torus L) (Lie N) := fun ℓ => w ℓ • atLink ℓ.1 (lieBasis N ℓ.2)
  have hc : ∀ ℓ ℓ'', |YMFlow.Lib.Critical.crd (S ℓ) ℓ''| ≤ w ℓ'' := fun ℓ ℓ'' => by
    simp only [S, crd_smul, crd_single]
    split_ifs with h'
    · rw [mul_one, h', abs_of_pos (hw _)]
    · rw [mul_zero, abs_zero]; exact (hw _).le
  have h1 := h (S ℓ) (hc ℓ)
  have h2 := h (S ℓ') (hc ℓ')
  have h3 := h ((2 : ℝ)⁻¹ • (S ℓ + S ℓ')) fun ℓ'' => by
    rw [crd_smul, crd_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have := abs_add_le (YMFlow.Lib.Critical.crd (S ℓ) ℓ'') (YMFlow.Lib.Critical.crd (S ℓ') ℓ'')
    have := hc ℓ ℓ''
    have := hc ℓ' ℓ''
    linarith
  have hs := D2_symm hF (S ℓ) (S ℓ')
  have e1 : Q ((2 : ℝ)⁻¹ • (S ℓ + S ℓ')) ((2 : ℝ)⁻¹ • (S ℓ + S ℓ')) =
      (Q (S ℓ) (S ℓ) + 2 * Q (S ℓ) (S ℓ') + Q (S ℓ') (S ℓ')) / 4 := by
    simp only [map_smul, map_add, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    rw [← hs]; ring
  have e2 : Q (S ℓ) (S ℓ') = w ℓ * w ℓ' * D2 F ℓ ℓ' := by
    simp only [S, map_smul, _root_.smul_apply, smul_eq_mul, D2, Q]; ring
  have h4 : |Q (S ℓ) (S ℓ')| ≤ 3 * C := by
    rw [e1] at h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hp : 0 < w ℓ * w ℓ' := mul_pos (hw _) (hw _)
  rw [e2, abs_mul, abs_of_pos hp] at h4
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  linarith

end One

/-! ## Coarse lines -/

section Line

variable {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {θ θ' : ℝ}
  {A A' : ∀ m, Field (Torus (Lc m)) (Lie N)} {u u' : FLab N → ℝ}

theorem CLine.add (h : YMFlow.Lib.Critical.CLine hL θ A u) (h' : YMFlow.Lib.Critical.CLine hL θ A' u') : YMFlow.Lib.Critical.CLine hL θ (fun m => A m + A' m) (u + u') := by
  obtain ⟨D, hD, h1⟩ := h.dec
  obtain ⟨D', hD', h1'⟩ := h'.dec
  refine ⟨⟨D + D', by positivity, ?_⟩, fun ℓ => ?_⟩
  · filter_upwards [h1, h1'] with m hm hm' ℓ
    rw [crd_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hm ℓ) (hm' ℓ))
  · simp only [crd_add]
    exact (h.cvg ℓ).add (h'.cvg ℓ)

theorem CLine.mono (h : YMFlow.Lib.Critical.CLine hL θ A u) (hθ : θ ≤ θ') : YMFlow.Lib.Critical.CLine hL θ' A u := by
  obtain ⟨D, hD, h1⟩ := h.dec
  refine ⟨⟨D, hD, h1.mono fun m hm ℓ => (hm ℓ).trans ?_⟩, h.cvg⟩
  have := (YMFlow.Lib.Critical.fSys N hL).nT_nonneg m ℓ
  gcongr

theorem pr_eq_ev {I : Type} {J : ℕ → Type} (S : YMFlow.Lib.Critical.Lft I J) (i i' : I) : ∀ᶠ m in atTop, (S.pr m i = S.pr m i' ↔ i = i') := by
  filter_upwards [S.lf_ev i, S.lf_ev i'] with m h h'
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  rw [← h, h1, h']

/-- The fields at one link. -/
theorem single_line (hθ : 0 ≤ θ) (ℓ : FLab N) :
    YMFlow.Lib.Critical.CLine hL θ (fun m => atLink ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ).1 (lieBasis N ℓ.2)) fun ℓ' => if ℓ' = ℓ then 1 else 0 := by
  refine ⟨⟨1, zero_le_one, Eventually.of_forall fun m ℓ' => ?_⟩, fun ℓ' => ?_⟩
  · rw [crd_single, one_mul]
    have h1 : 1 ≤ Real.exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ') :=
      Real.one_le_exp (mul_nonneg hθ ((YMFlow.Lib.Critical.fSys N hL).nT_nonneg m ℓ'))
    split_ifs
    · rwa [abs_one]
    · rw [abs_zero]; linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [pr_eq_ev (YMFlow.Lib.Critical.fSys N hL).toLft ℓ' ℓ] with m hm
    rw [crd_single]
    exact if_congr hm.symm rfl rfl

end Line

/-! ## The families -/

variable {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {θ θ' : ℝ}
  {E : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ} {e : (FLab N → ℝ) → ℝ}

/-- Functions on the tori whose quadratic parts converge along every growing convergent sequence of fields. -/
structure DFam (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (θ : ℝ) (E : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ)
    (e : (FLab N → ℝ) → ℝ) : Prop where
  θ0 : 0 < θ
  sm : ∀ m, ContDiffAt ℝ 2 (E m) 0
  lim : ∀ (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) (A : ∀ n, Field (Torus (Lc (ψ n))) (Lie N)) (u : FLab N → ℝ),
    YMFlow.Lib.Critical.CLine (Lc := fun n => Lc (ψ n)) (hL.comp hψ) θ A u →
      Tendsto (fun n => taylorCoeff 2 fun s : ℝ => E (ψ n) (s • A n)) atTop (𝓝 (e u))

variable (h : DFam hL θ E e)
include h

theorem DFam.lim_id {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} (hA : YMFlow.Lib.Critical.CLine hL θ A u) :
    Tendsto (fun m => fderiv ℝ (fderiv ℝ (E m)) 0 (A m) (A m)) atTop (𝓝 (2 * e u)) := by
  have h1 := (h.lim id tendsto_id A u hA).const_mul 2
  refine h1.congr fun m => ?_
  show 2 * taylorCoeff 2 (fun s : ℝ => E m (s • A m)) = _
  rw [tq_eq (h.sm m)]; ring

/-- The bound of the quadratic forms, by compactness. -/
theorem DFam.bound : ∃ C : ℝ, ∃ M : ℕ, ∀ m, M ≤ m → ∀ A : Field (Torus (Lc m)) (Lie N),
    (∀ ℓ, |YMFlow.Lib.Critical.crd A ℓ| ≤ Real.exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ)) → |fderiv ℝ (fderiv ℝ (E m)) 0 A A| ≤ C := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ n : ℕ, ∃ m, n ≤ m ∧ ∃ A : Field (Torus (Lc m)) (Lie N),
      (∀ ℓ, |YMFlow.Lib.Critical.crd A ℓ| ≤ Real.exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ)) ∧ (n : ℝ) < |fderiv ℝ (fderiv ℝ (E m)) 0 A A| :=
    fun n => hcon n n
  choose μ hμ A hA hbig using hcon'
  set a : ℕ → FLab N → ℝ := fun n ℓ => YMFlow.Lib.Critical.crd (A n) ((YMFlow.Lib.Critical.fSys N hL).pr (μ n) ℓ)
  have hK : IsCompact (Set.univ.pi fun ℓ : FLab N =>
      Set.Icc (-Real.exp (θ * (pdist ℓ.1.1 0 : ℝ))) (Real.exp (θ * (pdist ℓ.1.1 0 : ℝ)))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have haK : ∀ n, a n ∈ Set.univ.pi fun ℓ : FLab N =>
      Set.Icc (-Real.exp (θ * (pdist ℓ.1.1 0 : ℝ))) (Real.exp (θ * (pdist ℓ.1.1 0 : ℝ))) := fun n ℓ _ => by
    refine abs_le.1 ?_
    refine (hA n _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h.θ0.le))
    exact (YMFlow.Lib.Critical.fSys N hL).nT_pr_le (μ n) ℓ
  obtain ⟨u, -, φ, hφ, hu⟩ := hK.tendsto_subseq haK
  have hψ : Tendsto (fun n => μ (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hφ.id_le n).trans (hμ (φ n))) tendsto_id
  have hl : YMFlow.Lib.Critical.CLine (Lc := fun n => Lc (μ (φ n))) (hL.comp hψ) θ (fun n => A (φ n)) u := by
    refine ⟨⟨1, zero_le_one, Eventually.of_forall fun n ℓ => ?_⟩, fun ℓ => (tendsto_pi_nhds.1 hu) ℓ⟩
    rw [one_mul]; exact hA (φ n) ℓ
  have h1 := ((h.lim _ hψ _ u hl).const_mul 2).abs
  refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h1
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [tq_eq (h.sm _)]
  have h2 := hbig (φ n)
  have h3 : ((n : ℕ) : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  have h4 : 2 * (fderiv ℝ (fderiv ℝ (E (μ (φ n)))) 0 (A (φ n)) (A (φ n)) / 2) =
    fderiv ℝ (fderiv ℝ (E (μ (φ n)))) 0 (A (φ n)) (A (φ n)) := by ring
  rw [h4]
  linarith

/-- **The decay of the second derivatives**, uniform in the torus. -/
theorem DFam.dec : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ ℓ ℓ', |D2 (E m) ℓ ℓ'| ≤
    C * Real.exp (-(θ * ((YMFlow.Lib.Critical.fSys N hL).nT m ℓ + (YMFlow.Lib.Critical.fSys N hL).nT m ℓ'))) := by
  obtain ⟨C, M, hC⟩ := h.bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC M le_rfl 0 fun ℓ => by
    simp only [YMFlow.Lib.Critical.crd, Pi.zero_apply, inner_zero_right, abs_zero]; exact (Real.exp_pos _).le)
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm ℓ ℓ'
  refine (D2_le (h.sm m) (fun _ => Real.exp_pos _) (hC m hm) ℓ ℓ').trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_neg]
  congr 2; ring

/-- The second derivatives converge. -/
theorem DFam.conv (ℓ ℓ' : FLab N) :
    ∃ q : ℝ, Tendsto (fun m => D2 (E m) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ')) atTop (𝓝 q) := by
  have h1 := single_line (hL := hL) h.θ0.le ℓ
  have h2 := single_line (hL := hL) h.θ0.le ℓ'
  refine ⟨_, ((((h.lim_id ((CLine.add (h := h1)) h2)).sub (h.lim_id h1)).sub (h.lim_id h2)).div_const 2).congr fun m => ?_⟩
  simp only [map_add, _root_.add_apply]
  rw [D2_symm (h.sm m) (atLink ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ').1 (lieBasis N ℓ'.2))]
  simp only [D2]
  have e1 : ∀ ℓ : FLab N, ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ).2 = ℓ.2 := fun _ => rfl
  rw [e1, e1]
  ring

/-- The limit of the second derivatives. -/
def DFam.q (ℓ ℓ' : FLab N) : ℝ := (h.conv ℓ ℓ').choose

theorem DFam.q_lim (ℓ ℓ' : FLab N) :
    Tendsto (fun m => D2 (E m) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ')) atTop (𝓝 (h.q ℓ ℓ')) :=
  (h.conv ℓ ℓ').choose_spec

theorem DFam.q_symm (ℓ ℓ' : FLab N) : h.q ℓ ℓ' = h.q ℓ' ℓ :=
  tendsto_nhds_unique (h.q_lim ℓ ℓ') ((h.q_lim ℓ' ℓ).congr fun m => D2_symm (h.sm m) _ _)

theorem DFam.q_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ ℓ', |h.q ℓ ℓ'| ≤
    C * Real.exp (-(θ * ((pdist ℓ.1.1 0 : ℝ) + (pdist ℓ'.1.1 0 : ℝ)))) := by
  obtain ⟨C, hC, hd⟩ := h.dec
  refine ⟨C, hC, fun ℓ ℓ' => le_of_tendsto (h.q_lim ℓ ℓ').abs ?_⟩
  filter_upwards [hd, (YMFlow.Lib.Critical.fSys N hL).lf_ev ℓ, (YMFlow.Lib.Critical.fSys N hL).lf_ev ℓ'] with m hm h1 h2
  have e1 : ∀ ℓ : FLab N, (YMFlow.Lib.Critical.fSys N hL).lf m ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) = ℓ →
      (YMFlow.Lib.Critical.fSys N hL).nT m ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) = (pdist ℓ.1.1 0 : ℝ) := fun ℓ h3 => by
    rw [← (YMFlow.Lib.Critical.fSys N hL).nT_lf, h3]; rfl
  have h3 := hm ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ')
  rwa [e1 ℓ h1, e1 ℓ' h2] at h3

/-- The insertion of one path into a kernel of the second order. -/
def c2 {A : Type} (t : A → A → ℝ) : (n : ℕ) → (Fin n → A) → ℝ
  | 2, ℓ => t (ℓ 0) (ℓ 1)
  | _, _ => 0

/-- **The limit is the insertion into the limit kernel.** -/
theorem DFam.e_eq (hθ' : 0 < θ') (h2 : 2 * θ' ≤ θ) {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}
    (hA : YMFlow.Lib.Critical.CLine hL θ' A u) : 2 * e u = ∑' p : FLab N × FLab N, h.q p.1 p.2 * (u p.1 * u p.2) := by
  obtain ⟨C, hC, hd⟩ := h.dec
  have h1 := YMFlow.Lib.Critical.insJ_tendsto (YMFlow.Lib.Critical.fSys N hL) (M := 1) (a := θ) (W := C) (x := 0) (n := 2) hθ' zero_le_one (by linarith)
    (c := fun m => c2 (D2 (E m))) (c' := c2 h.q) (δ := fun m ℓ => (YMFlow.Lib.Critical.fSys N hL).nT m ℓ) hC
    (fun m ℓ => (YMFlow.Lib.Critical.fSys N hL).nT_nonneg m ℓ) (fun m ℓ => by rw [zero_add]) ?_ hA.UDec ?_ hA.UCvg le_rfl
  · have e0 : ∀ {B : Type} (t : B → B → ℝ) (v : ℕ → B → ℝ),
        2 * YMFlow.Lib.Critical.insJ (c2 t) v 2 = ∑' p : B × B, t p.1 p.2 * (v 1 p.1 * v 1 p.2) := fun t v => by
      simp only [YMFlow.Lib.Critical.insJ, c2, zero_mul, tsum_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h3 := h1.const_mul 2
    simp only [e0] at h3
    refine tendsto_nhds_unique (h.lim_id ((CLine.mono (h := hA)) (by linarith))) (h3.congr fun m => ?_)
    rw [YMFlow.Lib.Critical.bilin_expand, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [YMFlow.Lib.Critical.crdJ_line, if_true]
    rfl
  · filter_upwards [hd] with m hm n hn ℓ
    match n, ℓ with
    | 0, ℓ => simp only [c2, abs_zero]; positivity
    | 1, ℓ => simp only [c2, abs_zero]; positivity
    | 2, ℓ => rw [Fin.sum_univ_two]; exact hm (ℓ 0) (ℓ 1)
    | n + 3, ℓ => omega
  · intro n hn ℓ
    match n, ℓ with
    | 0, ℓ => exact tendsto_const_nhds
    | 1, ℓ => exact tendsto_const_nhds
    | 2, ℓ => exact h.q_lim (ℓ 0) (ℓ 1)
    | n + 3, ℓ => omega

end YMFlow.M3.Proofs.FieldEnergyS
