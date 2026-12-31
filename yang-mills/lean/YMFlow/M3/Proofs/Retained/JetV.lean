module

public import YMFlow.M3.Proofs.Retained.MixC
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# x.retained, stage E11: functions on tori whose jets at the flat field vanish in the limit

`comp_jets`: if the derivatives of orders `1, …, n` of `g_m` at `Q(x)` tend to zero, so do those of `g_m ∘ Q` at `x`. `line_it`: the derivatives
along a line of a derivative are derivatives of higher order. `lhs_zero`: if the derivatives of `F_m(exp B)` at `B = 0` at all projected links
tend to zero, then so do the coefficients in `s` of the derivatives of `B ↦ F_m(exp(B)exp(sA))` for every `A` of finite support.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

/-! ## Compositions -/

section Gen

variable {ι E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι}

theorem cnt (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun h => ENat.coe_ne_top n (WithTop.coe_injective h)

/-- **The jets of a composition.** -/
theorem comp_jets {g : ι → V → ℝ} {Q : E → V} {x : E} {n : ℕ} (hg : ∀ m, ContDiffAt ℝ n (g m) (Q x)) (hQ : ContDiffAt ℝ n Q x)
    (hj : ∀ k, 1 ≤ k → k ≤ n → ∀ w, Tendsto (fun m => iteratedFDeriv ℝ k (g m) (Q x) w) l (𝓝 0)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n)
    (v : Fin i → E) : Tendsto (fun m => iteratedFDeriv ℝ i (fun y => g m (Q y)) x v) l (𝓝 0) := by
  have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have e : ∀ m, iteratedFDeriv ℝ i (fun y => g m (Q y)) x v = ∑ c : OrderedFinpartition i,
      iteratedFDeriv ℝ c.length (g m) (Q x) (c.applyOrderedFinpartition (fun k => iteratedFDeriv ℝ (c.partSize k) Q x) v) := fun m => by
    have h := iteratedFDeriv_comp (hg m) hQ hi'
    have h' : iteratedFDeriv ℝ i (fun y => g m (Q y)) x = _ := h
    rw [h']
    unfold FormalMultilinearSeries.taylorComp
    rw [_root_.sum_apply]
    rfl
  simp only [e]
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (OrderedFinpartition i)))]
  exact tendsto_finsetSum _ fun c _ => hj c.length (c.length_pos h1) (c.length_le.trans hi) _

/-- **Derivatives along a line.** -/
theorem line_it {d : ℕ} (e : E) (v : Fin d → E) (n : ℕ) : ∃ w : Fin (d + n) → E, ∀ h : E → ℝ, ContDiffAt ℝ (d + n : ℕ) h 0 →
    ∀ᶠ s : ℝ in 𝓝 0, iteratedDeriv n (fun s : ℝ => iteratedFDeriv ℝ d h (s • e) v) s = iteratedFDeriv ℝ (d + n) h (s • e) w := by
  induction n with
  | zero => exact ⟨v, fun h _ => Eventually.of_forall fun s => by rw [iteratedDeriv_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Fin.cons e w, fun h hh => ?_⟩
    have hl : Tendsto (fun s : ℝ => s • e) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun s : ℝ => s • e := continuous_id.smul continuous_const
      have h3 := h2.tendsto 0
      rwa [zero_smul] at h3
    have h1 := (hw h (hh.of_le (by exact_mod_cast (Nat.le_succ (d + n))))).eventually_nhds
    filter_upwards [h1, hl.eventually (hh.eventually (cnt _))] with s h1 h2
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h1]
    have h3 : DifferentiableAt ℝ (iteratedFDeriv ℝ (d + n) h) (s • e) :=
      h2.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (d + n))
    have h4 : HasDerivAt (fun s : ℝ => s • e) e s := by
      have := (hasDerivAt_id s).smul_const e
      rwa [one_smul] at this
    have h5 := h3.hasFDerivAt.comp_hasDerivAt s h4
    have h6 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (d + n) => E) ℝ w).hasFDerivAt
      (x := iteratedFDeriv ℝ (d + n) h (s • e))).comp_hasDerivAt s h5
    have h7 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ (d + n) h (s • e) w) (fderiv ℝ (iteratedFDeriv ℝ (d + n) h) (s • e) e w) s := h6
    rw [h7.deriv]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := h) (x := s • e) (Fin.cons e w : Fin (d + n + 1) → E)).symm

/-- A partial derivative. -/
theorem part_it {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {h : B × ℝ → ℝ} {d : ℕ} {s : ℝ} (hh : ContDiffAt ℝ d h (0, s)) (b : Fin d → B) :
    iteratedFDeriv ℝ d (fun β => h (β, s)) 0 b = iteratedFDeriv ℝ d h (0, s) fun r => (b r, 0) := by
  have h1 : ContDiffAt ℝ d (fun z : B × ℝ => h (z + (0, s))) 0 := by
    refine ContDiffAt.comp (g := h) (f := fun z : B × ℝ => z + (0, s)) 0 ?_ (contDiffAt_id.add contDiffAt_const)
    rw [zero_add]; exact hh
  have h2 := it_lin (ContinuousLinearMap.inl ℝ B ℝ) h1 b
  have e : (fun β => h (β, s)) = fun β => h (ContinuousLinearMap.inl ℝ B ℝ β + (0, s)) := funext fun β => by
    rw [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [e, h2, iteratedFDeriv_comp_add_right, zero_add]
  rfl

/-- **The coefficients of the derivatives of a composition.** -/
theorem mixed_zero {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ι → V → ℝ} {Q : B × ℝ → V} {d n : ℕ} (hd : 1 ≤ d)
    (hg : ∀ m, ContDiffAt ℝ (d + n : ℕ) (g m) (Q 0)) (hQ : ContDiffAt ℝ (d + n : ℕ) Q 0)
    (hj : ∀ k, 1 ≤ k → k ≤ d + n → ∀ w, Tendsto (fun m => iteratedFDeriv ℝ k (g m) (Q 0) w) l (𝓝 0)) (b : Fin d → B) :
    Tendsto (fun m => taylorCoeff n fun s : ℝ => iteratedFDeriv ℝ d (fun β => g m (Q (β, s))) 0 b) l (𝓝 0) := by
  obtain ⟨w, hw⟩ := line_it ((0, 1) : B × ℝ) (fun r => ((b r, 0) : B × ℝ)) n
  have hs : ∀ m, ContDiffAt ℝ (d + n : ℕ) (fun z => g m (Q z)) 0 := fun m => ContDiffAt.comp (g := g m) (f := Q) 0 (hg m) hQ
  have hl : Tendsto (fun s : ℝ => ((0, s) : B × ℝ)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have e0 : ∀ s : ℝ, s • ((0, 1) : B × ℝ) = (0, s) := fun s => by rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have e : ∀ m, taylorCoeff n (fun s : ℝ => iteratedFDeriv ℝ d (fun β => g m (Q (β, s))) 0 b) =
      iteratedFDeriv ℝ (d + n) (fun z => g m (Q z)) 0 w / n.factorial := fun m => by
    have h1 : (fun s : ℝ => iteratedFDeriv ℝ d (fun β => g m (Q (β, s))) 0 b) =ᶠ[𝓝 0]
        fun s => iteratedFDeriv ℝ d (fun z => g m (Q z)) (s • ((0, 1) : B × ℝ)) fun r => (b r, 0) := by
      filter_upwards [hl.eventually ((hs m).eventually (cnt _))] with s h2
      rw [e0]
      exact part_it (h := fun z => g m (Q z)) (h2.of_le (by exact_mod_cast Nat.le_add_right d n)) b
    rw [YMFlow.Lib.Misc.taylorCoeff_congr h1 n]
    unfold taylorCoeff
    have h3 := (hw _ (hs m)).self_of_nhds
    rw [zero_smul] at h3
    rw [h3]
  simp only [e]
  have h := (comp_jets hg hQ hj (hd.trans (Nat.le_add_right d n)) le_rfl w).div_const (n.factorial : ℝ)
  rwa [zero_div] at h

end Gen

/-! ## Finitely many links of a torus -/

section Tor

variable {N : ℕ} {L : ℕ+} (S : Finset (Link ℤ))

/-- Fields on finitely many links, on a torus. -/
def pS (L : ℕ+) : (S → Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun f => ∑ e : S, if projLink L e.1 = f then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Lie N) e else 0

theorem pS_apply (x : S → Lie N) (f : Link (Torus L)) : pS S L x f = ∑ e : S, if projLink L e.1 = f then x e else 0 := by
  unfold pS
  rw [ContinuousLinearMap.pi_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

theorem pS_sum (x : S → Lie N) : pS S L x =
    ∑ q : S × LieIdx N, (inner ℝ (lieBasis N q.2) (x q.1) : ℝ) • atLink (projLink L q.1.1) (lieBasis N q.2) := by
  funext f
  rw [pS_apply, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : projLink L e.1 = f
  · subst h
    rw [if_pos rfl]
    refine ((lieBasis N).sum_repr' (x e)).symm.trans (Finset.sum_congr rfl fun α _ => ?_)
    rw [Pi.smul_apply, atLink, Pi.single_eq_same]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun α _ => ?_).symm
    rw [Pi.smul_apply, atLink, Pi.single_eq_of_ne (Ne.symm h), smul_zero]

variable {S}

theorem pS_on (hi : Function.Injective fun e : S => projLink L e.1) (x : S → Lie N) (e : S) : pS S L x (projLink L e.1) = x e := by
  rw [pS_apply, Finset.sum_eq_single e (fun e' _ h => if_neg fun h' => h (hi h')) (by simp), if_pos rfl]

theorem pS_off (x : S → Lie N) {f : Link (Torus L)} (h : ∀ e : S, projLink L e.1 ≠ f) : pS S L x f = 0 := by
  rw [pS_apply]; exact Finset.sum_eq_zero fun e _ => if_neg (h e)

/-- The product of two fields on the links of `S`. -/
def qS (α : S → Lie N) (z : (S → Lie N) × ℝ) : S → Lie N := fun e => Lg (z.1 e, z.2 • α e)

theorem qS_sm {ρ : ℝ} (O : LgOk N ρ) (α : S → Lie N) : ContDiffAt ℝ (7 : ℕ) (qS α) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  refine ContDiffAt.comp (g := Lg (N := N)) (f := fun z : (S → Lie N) × ℝ => (z.1 e, z.2 • α e)) 0 ?_ ?_
  · have h0 : ((0 : (S → Lie N) × ℝ).1 e, (0 : (S → Lie N) × ℝ).2 • α e) = ((0 : Lie N), (0 : Lie N)) := Prod.ext rfl (zero_smul ℝ _)
    rw [h0]
    exact O.sm 0 0 (by rw [norm_zero]; exact O.pos) (by rw [norm_zero]; exact O.pos)
  · exact ((contDiff_apply ℝ (Lie N) e).comp contDiff_fst).contDiffAt.prodMk (contDiffAt_snd.smul contDiffAt_const)

theorem qS_zero {ρ : ℝ} (O : LgOk N ρ) (α : S → Lie N) : qS α 0 = 0 := funext fun e => by
  show Lg ((0 : Lie N), (0 : ℝ) • α e) = 0
  rw [zero_smul, O.zl 0 (by rw [norm_zero]; exact O.pos)]

/-- The product of two fields on finitely many links. -/
theorem pS_mul {ρ : ℝ} (O : LgOk N ρ) (hi : Function.Injective fun e : S => projLink L e.1) (α β : S → Lie N) (s : ℝ) (hβ : ‖β‖ < ρ)
    (hα : ∀ e, ‖s • α e‖ < ρ) : expMul (pS S L β) (expField (s • pS S L α)) = expField (pS S L (qS α (β, s))) := by
  funext f
  by_cases h : ∃ e : S, projLink L e.1 = f
  · obtain ⟨e, rfl⟩ := h
    show expSU (pS S L β _) * expSU (s • pS S L α _) = expSU (pS S L _ _)
    rw [pS_on hi, pS_on hi, pS_on hi]
    exact (O.ex _ _ ((norm_le_pi_norm β e).trans_lt hβ) (hα e)).symm
  · have h' : ∀ e : S, projLink L e.1 ≠ f := fun e he => h ⟨e, he⟩
    show expSU (pS S L β _) * expSU (s • pS S L α _) = expSU (pS S L _ _)
    rw [pS_off _ h', pS_off _ h', pS_off _ h', smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul]

/-- Two links have different projections on the large tori. -/
theorem proj_inj_ev {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (S : Finset (Link ℤ)) :
    ∀ᶠ m in atTop, Function.Injective fun e : S => projLink (L m) e.1 := by
  have h : ∀ᶠ m in atTop, ∀ e : S, YMFlow.Lib.Torus.lft (proj (L m) e.1.1) = e.1.1 := eventually_all.2 fun e => lft_proj_ev hL e.1.1
  filter_upwards [h] with m hm e e' he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  refine Subtype.ext (Prod.ext ?_ h2)
  rw [← hm e, ← hm e', h1]

end Tor

/-! ## The left side -/

section Main

variable {N : ℕ} {ι : Type} {l : Filter ι} {L : ι → ℕ+} {F : ∀ m, Field (Torus (L m)) (SU N) → ℝ} {n₀ : ℕ}

/-- A smooth function is smooth in the coordinates `exp(B)U`. -/
theorem smT_chart {L : ℕ+} {F : Field (Torus L) (SU N) → ℝ} (h : IsSmoothT F) (U : Field (Torus L) (SU N)) (n : ℕ) :
    ContDiffAt ℝ n (fun B => F (expMul B U)) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart F Finset.univ U) (YMFlow.Lib.Misc.iotaU L 0) := by rw [map_zero]; exact h U
  have h2 := h1.comp (0 : Field (Torus L) (Lie N)) (YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun B => ?_)).of_le (by exact_mod_cast le_top)
  show F _ = F (expMul (extendZero Finset.univ (YMFlow.Lib.Misc.iotaU L B)) U)
  congr 2
  funext e
  simp [extendZero, YMFlow.Lib.Misc.iotaU]

theorem expMul_one {R : Type} [CommRing R] (B : Field R (Lie N)) : expMul B 1 = expField B := funext fun _ => mul_one _

/-- The derivatives along `exp(B)exp(sA)` in the coordinates of finitely many links. -/
theorem lhs_ev {L : ℕ+} {F : Field (Torus L) (SU N) → ℝ} {ρ : ℝ} (O : LgOk N ρ) {S : Finset (Link ℤ)} {d : ℕ}
    (hF : ∀ U, ContDiffAt ℝ d (fun B => F (expMul B U)) 0) (hi : Function.Injective fun e : S => projLink L e.1) (α : S → Lie N)
    (b : Fin d → S → Lie N) : (fun s : ℝ => iteratedFDeriv ℝ d (fun B => F (expMul B (expField (s • pS S L α)))) 0 fun r => pS S L (b r)) =ᶠ[𝓝 0]
      fun s => iteratedFDeriv ℝ d (fun β => F (expField (pS S L (qS α (β, s))))) 0 b := by
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ e, ‖s • α e‖ < ρ := eventually_all.2 fun e =>
    (tendsto_line (α e)).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact O.pos))
  filter_upwards [hs] with s hs
  rw [← it_lin (pS S L) (hF _) b]
  refine it_congr ?_ _
  filter_upwards [ball_mem_nhds (0 : S → Lie N) O.pos] with β hβ
  rw [pS_mul O hi α β s (mem_ball_zero_iff.1 hβ) hs]

/-- They are smooth in `s`. -/
theorem lhs_c2 {L : ℕ+} {F : Field (Torus L) (SU N) → ℝ} {ρ : ℝ} (O : LgOk N ρ) {S : Finset (Link ℤ)} {d : ℕ} (hd7 : d + 2 ≤ 7)
    (hF : ∀ U, ContDiffAt ℝ (d + 2 : ℕ) (fun B => F (expMul B U)) 0) (hi : Function.Injective fun e : S => projLink L e.1) (α : S → Lie N)
    (b : Fin d → S → Lie N) : ContDiffAt ℝ 2 (fun s : ℝ => iteratedFDeriv ℝ d (fun B => F (expMul B (expField (s • pS S L α)))) 0
      fun r => pS S L (b r)) 0 := by
  set h : (S → Lie N) × ℝ → ℝ := fun z => F (expField (pS S L (qS α z)))
  have h0 : ContDiffAt ℝ (d + 2 : ℕ) h 0 := by
    refine ContDiffAt.comp (g := fun x => F (expField (pS S L x))) (f := qS α) 0 ?_ ((qS_sm O α).of_le (by exact_mod_cast hd7))
    rw [qS_zero O]
    have h1 : ContDiffAt ℝ (d + 2 : ℕ) (fun B => F (expField B)) (pS S L 0) := by
      rw [map_zero]
      simpa only [expMul_one] using hF 1
    exact h1.comp (0 : S → Lie N) (pS S L).contDiff.contDiffAt
  have hl : ContDiffAt ℝ 2 (fun s : ℝ => ((0, s) : (S → Lie N) × ℝ)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have h2 : ContDiffAt ℝ 2 (fun s : ℝ => iteratedFDeriv ℝ d h (0, s) fun r => (b r, 0)) 0 := by
    have h3 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ d h) ((0 : S → Lie N), (0 : ℝ)) :=
      ContDiffAt.iteratedFDeriv_right (n := (d + 2 : ℕ)) h0 (by rw [add_comm]; exact_mod_cast le_rfl)
    have h4 : ContDiffAt ℝ 2 (fun s : ℝ => iteratedFDeriv ℝ d h (0, s)) 0 := ContDiffAt.comp (g := iteratedFDeriv ℝ d h) 0 h3 hl
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => (S → Lie N) × ℝ) ℝ fun r => (b r, 0)).contDiff.contDiffAt.comp (0 : ℝ) h4
  refine h2.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ (d + 2 : ℕ) h (0, s) := hl.continuousAt.eventually (h0.eventually (cnt _))
  filter_upwards [lhs_ev O (fun U => (hF U).of_le (by exact_mod_cast Nat.le_add_right d 2)) hi α b, h5] with s h6 h7
  rw [h6]
  exact part_it (h := h) (h7.of_le (by exact_mod_cast Nat.le_add_right d 2)) b

variable (hF : ∀ m U, ContDiffAt ℝ n₀ (fun B => F m (expMul B U)) 0)
  (hj : ∀ k, 1 ≤ k → k ≤ n₀ → ∀ is : Fin k → FLab N,
    Tendsto (fun m => dirDeriv (fun B => F m (expField B)) 0 (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2) l (𝓝 0))

include hF hj

/-- The jets on finitely many links. -/
theorem jets_S (S : Finset (Link ℤ)) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n₀) (w : Fin k → S → Lie N) :
    Tendsto (fun m => iteratedFDeriv ℝ k (fun x => F m (expField (pS S (L m) x))) 0 w) l (𝓝 0) := by
  have hs : ∀ m, ContDiffAt ℝ k (fun B => F m (expField B)) 0 := fun m => by
    have := (hF m 1).of_le (show (k : WithTop ℕ∞) ≤ n₀ by exact_mod_cast hk)
    simpa only [expMul_one] using this
  have e : ∀ m, iteratedFDeriv ℝ k (fun x => F m (expField (pS S (L m) x))) 0 w =
      ∑ q : Fin k → S × LieIdx N, (∏ r, (inner ℝ (lieBasis N (q r).2) (w r (q r).1) : ℝ)) *
        dirDeriv (fun B => F m (expField B)) 0 (fun r => projLink (L m) (q r).1.1) fun r => lieBasis N (q r).2 := fun m => by
    rw [it_lin (pS S (L m)) (hs m) w]
    simp only [pS_sum]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, dirDeriv_eq_iter (hs m)]
  simp only [e]
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin k → S × LieIdx N)))]
  refine tendsto_finsetSum _ fun q _ => ?_
  have h := (hj k h1 hk fun r => ((q r).1.1, (q r).2)).const_mul (∏ r, (inner ℝ (lieBasis N (q r).2) (w r (q r).1) : ℝ))
  rwa [mul_zero] at h

/-- **The derivatives along `exp(B)exp(sA)` tend to zero for `A` of finite support.** -/
theorem lhs_zero {ρ : ℝ} (O : LgOk N ρ) (S : Finset (Link ℤ)) (hi : ∀ᶠ m in l, Function.Injective fun e : S => projLink (L m) e.1)
    (α : S → Lie N) {d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n₀) (hn7 : d + 2 ≤ 7) (b : Fin d → S → Lie N) :
    Tendsto (fun m => tT fun s : ℝ => iteratedFDeriv ℝ d (fun B => F m (expMul B (expField (s • pS S (L m) α)))) 0 fun r => pS S (L m) (b r))
      l (𝓝 0) := by
  have key : ∀ n ≤ 2, Tendsto (fun m => taylorCoeff n fun s : ℝ => iteratedFDeriv ℝ d (fun β => F m (expField (pS S (L m) (qS α (β, s))))) 0 b) l (𝓝 0) :=
    fun n hn2 => mixed_zero (g := fun m x => F m (expField (pS S (L m) x))) hd
      (fun m => by
        rw [qS_zero O]
        have h1 : ContDiffAt ℝ (d + n : ℕ) (fun B => F m (expField B)) (pS S (L m) 0) := by
          rw [map_zero]
          have := (hF m 1).of_le (show ((d + n : ℕ) : WithTop ℕ∞) ≤ n₀ by exact_mod_cast (Nat.add_le_add_left hn2 d).trans hn)
          simpa only [expMul_one] using this
        exact h1.comp (0 : S → Lie N) (pS S (L m)).contDiff.contDiffAt)
      ((qS_sm O α).of_le (by exact_mod_cast (Nat.add_le_add_left hn2 d).trans hn7))
      (fun k h1 hk w => by
        rw [qS_zero O]
        exact jets_S hF hj S h1 (hk.trans ((Nat.add_le_add_left hn2 d).trans hn)) w) b
  have hz : (T3.mk fun n => (fun _ : ℕ => (0 : ℝ)) n) = 0 := rfl
  have h2 : Tendsto (fun m => tT fun s : ℝ => iteratedFDeriv ℝ d (fun β => F m (expField (pS S (L m) (qS α (β, s))))) 0 b) l (𝓝 0) := by
    rw [← hz]
    exact (tendsto_pi_nhds (f := fun m => (tT fun s : ℝ => iteratedFDeriv ℝ d (fun β => F m (expField (pS S (L m) (qS α (β, s))))) 0 b : T3))
      (g := (T3.mk fun n => (fun _ : ℕ => (0 : ℝ)) n : T3))).2 fun n => key n (Nat.lt_succ_iff.1 n.2)
  refine h2.congr' (hi.mono fun m hm => (tT_congr ?_).symm)
  exact lhs_ev O (fun U => (hF m U).of_le (by exact_mod_cast (Nat.le_add_right d 2).trans hn)) hm α b

end Main

end YMFlow.M3.Proofs.Retained
