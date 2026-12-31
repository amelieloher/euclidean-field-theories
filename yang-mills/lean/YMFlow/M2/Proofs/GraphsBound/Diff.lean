module
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Graphs.PJ1
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor27

/-!
# GraphsBound: the differences of two heat recursions (part (ii))

Two recursions with covariances `Γ`, `Γ'` and seeds `Y`, `Y'`: if `|Γ - Γ'| ≤ g t`, `m_ρ(Γ - Γ') ≤ m t` and the seeds
of the weights `1, …, j₀` differ by at most `M t`, then `‖U_{j,k,d} - U'_{j,k,d}‖_ρ ≤ e_k t` for `1 ≤ j ≤ j₀`
(the difference bounds follow by multilinearity). The tsums are split by the summability conjuncts
of x.heatops. `trace_sub`, `join_sub_left`, `join_sub_right`, `sym_sub`, `kernANorm_triple_le` are copied from
`GraphsTorus/Lin.lean`, `GraphsTorus/Induct.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type}

/-! ## Linearity of the trace, the join and `Sym` -/

theorem trace_gsub (Γ Γ' : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) (s : Fin d → MSlot Fi Co N)
    (h1 : MKern.TraceSummable Γ F s) (h2 : MKern.TraceSummable Γ' F s) :
    MKern.trace (fun x y => Γ x y - Γ' x y) F s = MKern.trace Γ F s - MKern.trace Γ' F s := by
  simp only [MKern.trace]
  rw [← h1.of_abs.tsum_sub h2.of_abs]
  exact tsum_congr fun t => by ring

theorem join_gsub (Γ Γ' : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) (h1 : MKern.JoinSummable Γ h F G s)
    (h2 : MKern.JoinSummable Γ' h F G s) :
    MKern.join (fun x y => Γ x y - Γ' x y) h F G s = MKern.join Γ h F G s - MKern.join Γ' h F G s := by
  simp only [MKern.join]
  rw [← h1.of_abs.tsum_sub h2.of_abs]
  refine tsum_congr fun t => ?_
  simp only [joinTerm]; ring

/-! ## The context -/

/-- Two covariances which are `t`-close, with their bounds at the rate `ρ`. -/
structure DCtx [CommRing R] [CoordAbs R] (N : ℕ) (pos : Fi ⊕ Co → Pt R) (ρ g m t : ℝ)
    (Γ Γ' : Fi → Fi → ℝ) : Prop where
  hO : HeatOps.Stmt N
  hr : 0 ≤ ρ
  hg0 : 0 ≤ g
  hm0 : 0 ≤ m
  ht0 : 0 ≤ t
  hg : ∀ x y, |Γ x y| ≤ g
  hg' : ∀ x y, |Γ' x y| ≤ g
  hgd : ∀ x y, |Γ x y - Γ' x y| ≤ g * t
  hm : lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ ≤ ENNReal.ofReal m
  hm' : lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ' ≤ ENNReal.ofReal m
  hmd : lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ (fun x y => Γ x y - Γ' x y) ≤ ENNReal.ofReal (m * t)

variable [CommRing R] [CoordAbs R] {pos : Fi ⊕ Co → Pt R} {ρ g m t : ℝ} {Γ Γ' : Fi → Fi → ℝ}

theorem ne_top_of_le_ofReal {a : ℝ≥0∞} {x : ℝ} (h : a ≤ ENNReal.ofReal x) : a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem trace_le' (hO : HeatOps.Stmt N) (hρ : 0 ≤ ρ) {Γ₀ : Fi → Fi → ℝ} {g' : ℝ} (hg0 : 0 ≤ g')
    (hg' : ∀ x y, |Γ₀ x y| ≤ g') {d : ℕ} (F : MKern Fi Co N (d + 2)) {B : ℝ}
    (hB : kernANorm pos ρ F ≤ ENNReal.ofReal B) :
    kernANorm pos ρ (MKern.trace Γ₀ F) ≤ ENNReal.ofReal (g' * B) := by
  refine (hO.1 _ _ _ pos ρ g' Γ₀ d F hρ hg').1.trans ?_
  rw [ENNReal.ofReal_mul hg0]; exact mul_le_mul' le_rfl hB

/-- The difference of the Laplacians. -/
theorem lap_dsub (X : DCtx N pos ρ g m t Γ Γ') {d : ℕ} (hd : 1 ≤ d) {F F' : MKern Fi Co N (d + 2)} {B e : ℝ}
    (hB0 : 0 ≤ B) (he0 : 0 ≤ e) (hF : kernANorm pos ρ F ≠ ⊤) (hF' : kernANorm pos ρ F' ≤ ENNReal.ofReal B)
    (hFF : kernANorm pos ρ (fun u => F u - F' u) ≤ ENNReal.ofReal (e * t)) :
    kernANorm pos ρ (fun u => MKern.lap Γ F u - MKern.lap Γ' F' u) ≤
      ENNReal.ofReal ((((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * ((g * e + g * B) * t)) := by
  have sZ := fun H (hH : kernANorm pos ρ H ≠ ⊤) => (X.hO.1 Fi Co R pos ρ g Γ d H X.hr X.hg).2 hd hH
  have sZ' := fun H (hH : kernANorm pos ρ H ≠ ⊤) => (X.hO.1 Fi Co R pos ρ g Γ' d H X.hr X.hg').2 hd hH
  have hF't := ne_top_of_le_ofReal hF'
  have e : (fun u => MKern.lap Γ F u - MKern.lap Γ' F' u) = fun u => (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) *
      (MKern.trace Γ (fun u => F u - F' u) u + MKern.trace (fun x y => Γ x y - Γ' x y) F' u) := by
    funext u
    simp only [MKern.lap]
    rw [Lib.SUChart.trace_sub _ u (sZ F hF u) (sZ F' hF't u), trace_gsub _ _ F' u (sZ F' hF't u) (sZ' F' hF't u)]
    ring
  have hc : 0 ≤ ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 := by positivity
  rw [e]
  refine (Lib.Resolvent.kernANorm_smul_le _ ρ _ _).trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  refine mul_le_mul' le_rfl ((Lib.Taylor.kernANorm_add_le _ ρ _ _).trans ?_)
  have h1 := trace_le' X.hO X.hr X.hg0 X.hg _ hFF
  have h2 := trace_le' X.hO X.hr (mul_nonneg X.hg0 X.ht0) X.hgd _ hF'
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by have := X.hg0; have := X.ht0; positivity)
    (by have := X.hg0; have := X.ht0; positivity)]
  congr 1; ring

/-- The difference of the gradient pairings. -/
theorem bilin_dsub (X : DCtx N pos ρ g m t Γ Γ') [CoordAbsLaws R] {p p' d : ℕ} (h : p + p' = d) (hd : 1 ≤ d)
    {F F' : MKern Fi Co N (p + 1)} {G G' : MKern Fi Co N (p' + 1)} {B e : ℝ} (hB0 : 0 ≤ B) (he0 : 0 ≤ e)
    (hF : kernANorm pos ρ F ≤ ENNReal.ofReal B) (hF' : kernANorm pos ρ F' ≤ ENNReal.ofReal B)
    (hG : kernANorm pos ρ G ≤ ENNReal.ofReal B) (hG' : kernANorm pos ρ G' ≤ ENNReal.ofReal B)
    (hFF : kernANorm pos ρ (fun u => F u - F' u) ≤ ENNReal.ofReal (e * t))
    (hGG : kernANorm pos ρ (fun u => G u - G' u) ≤ ENNReal.ofReal (e * t)) :
    kernANorm pos ρ (fun u => MKern.bilin Γ h F G u - MKern.bilin Γ' h F' G' u) ≤
      ENNReal.ofReal (((p : ℝ) + 1) * ((p' : ℝ) + 1) * (m * (B * (2 * e + B)) * t)) := by
  have sJ := fun (Γ₀ : Fi → Fi → ℝ) (hm : lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ₀ ≠ ⊤)
    (F₀ : MKern Fi Co N (p + 1)) (G₀ : MKern Fi Co N (p' + 1))
    (hF₀ : kernANorm pos ρ F₀ ≠ ⊤) (hG₀ : kernANorm pos ρ G₀ ≠ ⊤) =>
    (X.hO.2.1 Fi Co R pos ρ Γ₀ p p' d h F₀ G₀ X.hr).2 hd hm hF₀ hG₀
  have hm := ne_top_of_le_ofReal X.hm
  have hm' := ne_top_of_le_ofReal X.hm'
  set J3 : MKern Fi Co N d := fun v => MKern.join Γ h (fun u => F u - F' u) G v +
    MKern.join Γ h F' (fun u => G u - G' u) v + MKern.join (fun x y => Γ x y - Γ' x y) h F' G' v
  have hv : ∀ v, MKern.join Γ h F G v - MKern.join Γ' h F' G' v = J3 v := fun v => by
    simp only [J3]
    rw [Lib.Misc.join_sub_left _ h G v (sJ Γ hm F G (ne_top_of_le_ofReal hF) (ne_top_of_le_ofReal hG) v)
      (sJ Γ hm F' G (ne_top_of_le_ofReal hF') (ne_top_of_le_ofReal hG) v),
      Lib.Misc.join_sub_right _ h F' v (sJ Γ hm F' G (ne_top_of_le_ofReal hF') (ne_top_of_le_ofReal hG) v)
      (sJ Γ hm F' G' (ne_top_of_le_ofReal hF') (ne_top_of_le_ofReal hG') v),
      join_gsub _ _ h F' G' v (sJ Γ hm F' G' (ne_top_of_le_ofReal hF') (ne_top_of_le_ofReal hG') v)
      (sJ Γ' hm' F' G' (ne_top_of_le_ofReal hF') (ne_top_of_le_ofReal hG') v)]
    ring
  have e : (fun u => MKern.bilin Γ h F G u - MKern.bilin Γ' h F' G' u) =
      fun u => (((p : ℝ) + 1) * ((p' : ℝ) + 1)) * MKern.sym J3 u := by
    funext u
    simp only [MKern.bilin, MKern.sym]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [hv]
  have hc : 0 ≤ ((p : ℝ) + 1) * ((p' : ℝ) + 1) := by positivity
  rw [e]
  refine (Lib.Resolvent.kernANorm_smul_le _ ρ _ _).trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  refine mul_le_mul' le_rfl ((X.hO.2.2.2.1 Fi Co R pos ρ d J3).trans ?_)
  have hJ := fun (Γ₀ : Fi → Fi → ℝ) (F₀ : MKern Fi Co N (p + 1)) (G₀ : MKern Fi Co N (p' + 1)) =>
    (X.hO.2.1 Fi Co R pos ρ Γ₀ p p' d h F₀ G₀ X.hr).1
  have hm0 := X.hm0
  have ht0 := X.ht0
  have j1 := (hJ Γ _ G).trans (Lib.Misc.ofReal_mul_le (by positivity) (Lib.Misc.ofReal_mul_le hm0 X.hm hFF) hG)
  have j2 := (hJ Γ F' _).trans (Lib.Misc.ofReal_mul_le (by positivity) (Lib.Misc.ofReal_mul_le hm0 X.hm hF') hGG)
  have j3 := (hJ _ F' G').trans (Lib.Misc.ofReal_mul_le (by positivity) (Lib.Misc.ofReal_mul_le (by positivity) X.hmd hF') hG')
  refine (Lib.Taylor.kernANorm_add_le _ ρ _ _).trans ((add_le_add ((Lib.Taylor.kernANorm_add_le _ ρ _ _).trans (add_le_add j1 j2))
    j3).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ## The recursion -/

/-- The summand of the quadratic term. -/
def qterm (Γ₀ : Fi → Fi → ℝ) (U : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d) (j k d : ℕ) (i : Fin j) (a : Fin (k + 1))
    (p : Fin (d + 1)) : MKern Fi Co N d := fun u =>
  if hi : 1 ≤ (i : ℕ) then MKern.bilin Γ₀ (p := p) (p' := d - p) (d := d) (by omega)
    (U i a (p + 1)) (U (j - i) (k - a) (d - p + 1)) u else 0

theorem heatQuad_eq (Γ₀ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j k d : ℕ) :
    heatQuad Γ₀ j (fun i _ => heatU Γ₀ Y i) k d =
      fun u => ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1), qterm Γ₀ (heatU Γ₀ Y) j k d i a p u := rfl

theorem eD_mono {n : ℕ} {g m M : ℝ} {Bk : ℕ → ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hB : ∀ k, 0 ≤ Bk k) {a k : ℕ} (h : a ≤ k) : Lib.Graphs.eD n g m M Bk a ≤ Lib.Graphs.eD n g m M Bk k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    have := Lib.Graphs.eD_nonneg (n := n) hg hm hM hB k
    have := hB k
    simp only [Lib.Graphs.eD]
    have : 0 ≤ ((n : ℝ) + 4) ^ 2 * (g * Lib.Graphs.eD n g m M Bk k + g * Bk k) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) *
          (((n : ℝ) + 3) ^ 2 * (m * (Bk k * (2 * Lib.Graphs.eD n g m M Bk k + Bk k)))) := by positivity
    linarith

theorem qterm_dsub (X : DCtx N pos ρ g m t Γ Γ') [CoordAbsLaws R] {U U' : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d}
    {n j k d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n + 2) {B e : ℝ} (hB0 : 0 ≤ B) (he0 : 0 ≤ e)
    (hU : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d', kernANorm pos ρ (U i a d') ≤ ENNReal.ofReal B)
    (hU' : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d', kernANorm pos ρ (U' i a d') ≤ ENNReal.ofReal B)
    (hUU : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d',
      kernANorm pos ρ (fun u => U i a d' u - U' i a d' u) ≤ ENNReal.ofReal (e * t))
    (i : Fin j) (a : Fin (k + 1)) (p : Fin (d + 1)) :
    kernANorm pos ρ (fun u => qterm Γ U j k d i a p u - qterm Γ' U' j k d i a p u) ≤
      ENNReal.ofReal (((n : ℝ) + 3) ^ 2 * (m * (B * (2 * e + B)) * t)) := by
  by_cases hi : 1 ≤ (i : ℕ)
  · simp only [qterm, dif_pos hi]
    refine (bilin_dsub X (p := p) (p' := d - p) (d := d) (by omega) hd hB0 he0
      (hU a (by omega) i hi i.isLt _) (hU' a (by omega) i hi i.isLt _)
      (hU (k - a) (by omega) (j - i) (by omega) (by omega) _) (hU' (k - a) (by omega) (j - i) (by omega) (by omega) _)
      (hUU a (by omega) i hi i.isLt _) (hUU (k - a) (by omega) (j - i) (by omega) (by omega) _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hp : ((p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by exact_mod_cast (by omega : (p : ℕ) + 1 ≤ n + 3)
    have hp' : ((d - p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by
      exact_mod_cast (by omega : d - (p : ℕ) + 1 ≤ n + 3)
    have hc : (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 3) ^ 2 := by
      rw [sq]; exact mul_le_mul hp hp' (by positivity) (by positivity)
    have := X.hm0
    have := X.ht0
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · simp only [qterm, dif_neg hi, sub_self]
    rw [show (fun _ : Fin d → MSlot Fi Co N => (0 : ℝ)) = 0 from rfl, Lib.Resolvent.kernANorm_zero]
    exact zero_le

/-- The difference after one step of the recursion. -/
theorem step_dsub (X : DCtx N pos ρ g m t Γ Γ') [CoordAbsLaws R] {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d}
    (hY : HeatSeedDeg Y) (hY' : HeatSeedDeg Y') {n j k d : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {B e : ℝ}
    (hB0 : 0 ≤ B) (he0 : 0 ≤ e)
    (hU : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ j → ∀ d', kernANorm pos ρ (heatU Γ Y i a d') ≤ ENNReal.ofReal B)
    (hU' : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ j → ∀ d', kernANorm pos ρ (heatU Γ' Y' i a d') ≤ ENNReal.ofReal B)
    (hUU : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ j → ∀ d',
      kernANorm pos ρ (fun u => heatU Γ Y i a d' u - heatU Γ' Y' i a d' u) ≤ ENNReal.ofReal (e * t)) :
    kernANorm pos ρ (fun u => heatU Γ Y j (k + 1) d u - heatU Γ' Y' j (k + 1) d u) ≤
      ENNReal.ofReal (((n : ℝ) + 4) ^ 2 * ((g * e + g * B) * t) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * (m * (B * (2 * e + B)) * t))) := by
  have hsub0 : ∀ {d : ℕ} (F : MKern Fi Co N d), kernANorm pos ρ (fun u => F u - F u) = 0 := by
    intro d F
    simp only [sub_self]
    exact Lib.Resolvent.kernANorm_zero _ ρ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Lib.Resolvent.heatU_deg_zero, Lib.Resolvent.heatU_deg_zero, hsub0]; exact zero_le
  by_cases hdj : j + 2 < d
  · rw [Lib.Resolvent.heatU_eq_zero_of X.hO _ hY hj hdj, Lib.Resolvent.heatU_eq_zero_of X.hO _ hY' hj hdj, hsub0]; exact zero_le
  have hdn : d ≤ n + 2 := by omega
  have e : (fun u => heatU Γ Y j (k + 1) d u - heatU Γ' Y' j (k + 1) d u) = fun u => ((k : ℝ) + 1)⁻¹ *
      ((MKern.lap Γ (heatU Γ Y j k (d + 2)) u - MKern.lap Γ' (heatU Γ' Y' j k (d + 2)) u) -
        2⁻¹ * ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1),
          (qterm Γ (heatU Γ Y) j k d i a p u - qterm Γ' (heatU Γ' Y') j k d i a p u)) := by
    funext u
    rw [Lib.Resolvent.heatU_succ, Lib.Resolvent.heatU_succ, if_neg (by omega), if_neg (by omega)]
    have h1 := congrFun (heatQuad_eq Γ Y j k d) u
    have h2 := congrFun (heatQuad_eq Γ' Y' j k d) u
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib]
    ring
  have hA := lap_dsub X hd hB0 he0 (ne_top_of_le_ofReal (hU k le_rfl j hj le_rfl (d + 2)))
    (hU' k le_rfl j hj le_rfl (d + 2)) (hUU k le_rfl j hj le_rfl (d + 2))
  have hm := X.hm0
  have ht := X.ht0
  have hg := X.hg0
  have hQ := Lib.Resolvent.kernANorm_triple_le pos ρ hjn hdn _ (by positivity)
    (qterm_dsub X (U := heatU Γ Y) (U' := heatU Γ' Y') hd hdn hB0 he0
      (fun a ha i hi hij d' => hU a ha i hi hij.le d') (fun a ha i hi hij d' => hU' a ha i hi hij.le d')
      (fun a ha i hi hij d' => hUU a ha i hi hij.le d'))
  rw [e]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  refine (Lib.Resolvent.kernANorm_smul_le _ ρ _ _).trans ((mul_le_mul' (Lib.Resolvent.enorm_inv_le_one hk)
    ((Lib.Resolvent.kernANorm_sub_le _ ρ _ _).trans (add_le_add hA ((Lib.Resolvent.kernANorm_smul_le _ ρ _ _).trans
      (mul_le_mul' (Lib.Resolvent.enorm_inv_le_one (by norm_num : (1 : ℝ) ≤ 2)) hQ))))).trans ?_)
  rw [one_mul, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
  have hd' : (d : ℝ) ≤ n + 2 := by exact_mod_cast hdn
  have hcoef : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- **The differences of two heat recursions** up to the weight `j₀ ≤ n`. -/
theorem diff_heatU (X : DCtx N pos ρ g m t Γ Γ') [CoordAbsLaws R] {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d}
    (hY : HeatSeedDeg Y) (hY' : HeatSeedDeg Y') {n j₀ : ℕ} (hj₀ : j₀ ≤ n) {Bk : ℕ → ℝ} (hB0 : ∀ k, 0 ≤ Bk k)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hU : ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d, kernANorm pos ρ (heatU Γ Y j a d) ≤ ENNReal.ofReal (Bk k))
    (hU' : ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d, kernANorm pos ρ (heatU Γ' Y' j a d) ≤ ENNReal.ofReal (Bk k))
    (hYY : ∀ j, 1 ≤ j → j ≤ j₀ → ∀ d, kernANorm pos ρ (fun u => Y j d u - Y' j d u) ≤ ENNReal.ofReal (M * t)) :
    ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ j₀ → ∀ d,
      kernANorm pos ρ (fun u => heatU Γ Y j a d u - heatU Γ' Y' j a d u) ≤
        ENNReal.ofReal (Lib.Graphs.eD n g m M Bk k * t) := by
  have hm := X.hm0
  have ht := X.ht0
  have hg := X.hg0
  intro k
  induction k with
  | zero =>
    intro a ha j hj hjn d
    obtain rfl : a = 0 := by omega
    rw [Lib.Resolvent.heatU_zero, Lib.Resolvent.heatU_zero]
    split_ifs
    · simp only [sub_self]
      rw [show (fun _ : Fin d → MSlot Fi Co N => (0 : ℝ)) = 0 from rfl, Lib.Resolvent.kernANorm_zero]; exact zero_le
    · rw [← Lib.Misc.sym_sub_GraphsTorus]
      exact (X.hO.2.2.2.1 Fi Co R pos ρ d _).trans (hYY j hj hjn d)
  | succ k ih =>
    intro a ha j hj hjn d
    rcases Nat.lt_or_ge a (k + 1) with h | h
    · exact (ih a (by omega) j hj hjn d).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (eD_mono hg hm hM0 hB0 (Nat.le_succ k)) ht))
    obtain rfl : a = k + 1 := by omega
    have he := Lib.Graphs.eD_nonneg (n := n) hg hm hM0 hB0 k
    refine (step_dsub X hY hY' (n := n) hj (by omega) (hB0 k) he
      (fun a ha i hi hij d' => hU k a ha i hi (by omega) d') (fun a ha i hi hij d' => hU' k a ha i hi (by omega) d')
      (fun a ha i hi hij d' => ih a ha i hi (by omega) d')).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hB0 k
    simp only [Lib.Graphs.eD]
    nlinarith [mul_nonneg he ht]

end YMFlow.M2.Proofs.GraphsBound
