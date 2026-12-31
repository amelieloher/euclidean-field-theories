module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Geometry
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Window
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# u.cal.forward-lipschitz

The target `CalRestrictedLipschitz.Stmt` (P2:L4803–4813): at a fixed depth the explicit window law
of a noisy forward step is Lipschitz in the input on the enlarged window, with a constant which
depends on `H`, the depth, the diameter and the radius.

The window law is the integral over the outcome words of the selected labels of a density in the
output spins. The density is obtained by changing variables in the observations at fixed fine
field; its Jacobian is the joint Jacobian of the word, normalized in the fibre. The noise factors
away from the window are removed, the word is then bounded in length, and every factor is
Lipschitz.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.CalRestrictedLipschitz

/-- Fields with all cutoffs positive, and their limits, lie in the chart. -/
private theorem mem_chart_of_mem_core {R n : ℕ} [NeZero R] {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t) {v : Config (Site R R) n} (hv : v ∈ core t n) :
    v ∈ chart t.τ := by
  obtain ⟨ht, hT, hgap⟩ := hg
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hT0 : 0 < t.T := ht.2.2.2.2.2.2.2.1
  have hp : (0 : ℝ) < Compact.p := by norm_num [Compact.p]
  have hchord : ∀ e : Bond R, Continuous fun q : Config (Site R R) n => chord q e := by
    intro e
    unfold chord
    exact ((continuous_subtype_val.comp (continuous_apply _)).sub
      (continuous_subtype_val.comp (continuous_apply _))).norm
  have hclosed : IsClosed {q : Config (Site R R) n |
      ∀ e, chord q e ^ Compact.p ≤ 201 / 100 * t.T} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun e =>
      isClosed_le ((hchord e).rpow_const fun _ => Or.inr hp.le) continuous_const
  have h : v ∈ {q : Config (Site R R) n | ∀ e, chord q e ^ Compact.p ≤ 201 / 100 * t.T} := by
    refine closure_minimal ?_ hclosed hv
    intro q hq e
    have hE : Ecut t.rate q ≤ 201 / 100 * t.T := by
      refine ciSup_le fun x => ?_
      have h1 : t.Ezero q x / t.T < 2 := by
        by_contra hcon
        have h2 := hq.2 x
        unfold Tests.χ at h2
        rw [t.cut.zero _ (not_lt.mp hcon)] at h2
        exact lt_irrefl _ h2
      rw [div_lt_iff₀ hT0] at h1
      have h3 := (hgap q x).2
      linarith
    exact (CompactMargins.chord_pow_le_Ecut q t.rate e).trans hE
  intro e
  have h0 : 0 ≤ chord v e := norm_nonneg _
  refine (Real.rpow_lt_rpow_iff h0 hτ.le hp).mp ((h e).trans_lt ?_)
  linarith

/-- The support of a level law lies in the closure of the fields with all cutoffs positive. -/
private theorem levelSupport_subset_core {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (ref : Bool) (i : Fin (s.J + 1)) [NeZero (s.sideAt ref i)]
    {v : Cal.Level s ref i} (hv : v ∈ Cal.levelSupport D t ref i) : v ∈ core t s.n := by
  unfold Cal.levelSupport at hv
  refine closure_mono (fun q hq => ?_) hv
  change 0 < compactWeight t (D.b i.val) ((D.laws ref).U i) q at hq
  unfold compactWeight at hq
  by_cases hc : q ∈ chart t.τ
  swap
  · rw [ite_eq_right hc] at hq
    exact absurd hq (lt_irrefl _)
  rw [ite_eq_left hc] at hq
  refine ⟨hc, fun x => lt_of_le_of_ne (t.cut.bounds _).1 fun h => ?_⟩
  have h0 : ∏ y, t.χ q y = 0 := Finset.prod_eq_zero (Finset.mem_univ x) h.symm
  rw [h0, mul_zero] at hq
  exact lt_irrefl _ hq

/-- A fine site whose ancestor is near the window belongs to the input window. -/
private theorem mem_inputWindow (s : Schedule) (hs : s.Valid) (i : Fin s.J)
    [NeZero (s.sideAt true i.succ)] (A : Finset (s.LevelSite true i.succ)) (radius : ℕ)
    (x : s.LevelSite true i.castSucc)
    (hx : Cal.ancestor s true i.castSucc i.succ x ∈ neighbourhood A radius) :
    x ∈ (Cal.Transition.forward i).inputWindow hs true A radius := by
  have key : ∀ j : Fin (s.J + 1), j = i.succ →
      letI := s.levelNeZero hs true j
      x ∈ Cal.descendants s hs true i.castSucc j
        (neighbourhood (A.image (Cal.ancestor s true i.succ j)) radius) := by
    rintro j rfl
    have h : A.image (Cal.ancestor s true i.succ i.succ) = A := by
      conv_rhs => rw [← Finset.image_id (s := A)]
      exact Finset.image_congr fun y _ => ancestor_self s true i.succ y
    have := s.levelNeZero hs true i.castSucc
    unfold Cal.descendants
    rw [h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact key _ (max_eq_right (Fin.castSucc_le_succ i))

/-- **u.cal.forward-lipschitz.** -/
theorem proof : CalRestrictedLipschitz.Stmt := by
  unfold CalRestrictedLipschitz.Stmt Cal.ForLargeRules
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨2, le_rfl, ?_⟩
  intro L _ _ core' _ _ hNoise kpen ζ _ _ _ _
  refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r _ hr _ _ _ _ _ _ _ => ?_⟩⟩
  obtain ⟨hn, -, -, hφ, ht, -, -, -, -, -, -, -, -, -, hCL, hrest⟩ := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hC, -⟩ := hrest
  have hC0 : 0 ≤ r.Cmove := zero_le_one.trans hC
  refine ⟨1, le_rfl, fun H hH depth' diam => ?_⟩
  set Bmax : ℝ := r.CL * (H + depth') with hBmax
  have hB : 0 ≤ Bmax :=
    mul_nonneg hCL.le (add_nonneg (zero_le_one.trans hH) (Nat.cast_nonneg _))
  set NA : ℕ := (2 * diam + 1) ^ 2 * (r.L ^ depth') ^ 2 with hNA
  set ρ : ℕ := ⌈r.Cmove * (1 + Real.log (max Bmax 1)) ^ r.Pmove⌉₊ with hρ
  refine ⟨4 * ρ + 1, by omega, fun radius hrad => ?_⟩
  set NS : ℕ := ⌊r.Cmove⌋₊ * (NA * (2 * (radius + 2 * ρ) + 1) ^ 2) with hNS
  set NK : ℕ := NA * (2 * (2 * radius) + 1) ^ 2 with hNK
  obtain ⟨Cs, hCs, hwin⟩ :=
    exists_window_le r.n r.Pmove r.Cmove Bmax r.t NS NK hn ht hC hB
  refine ⟨Cs, hCs, fun s hs D hsH E hE i hdepth A hA hdiam v hv v' hv' => ?_⟩
  obtain ⟨hsn, hsL, -, -, -, -, heq, -, -, hclock, -, hguard, -⟩ := hE.1
  rw [← hsn] at hwin
  have hn' : 3 ≤ s.n := hsn ▸ hn
  let := (D.steps true i).order
  have := s.levelNeZero hs true i.castSucc
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true (Fin.last s.J)
  obtain ⟨hprop, hsmooth, hobs, -, hb, -⟩ := (heq true).2.2.1 i
  have hf : StepFacts (g := s.grid hs true i) (D.steps true i).data r.φ r.t r.Cmove r.cDrop
      r.cPath r.Pmove :=
    ⟨⟨_, _, _, _, hobs⟩, hprop, hsmooth, hφ, ht, hn',
      hs.2.2.2.2.2.2.2.2.1 true (i.val + 1) i.isLt⟩
  have hJ : s.J - i.val ≤ depth' := hdepth
  have hbB : (D.steps true i).data.b ≤ Bmax := by
    rw [hb]
    refine (hclock.2.2.2.2.1 i.val i.isLt.le).2.2.trans ?_
    rw [hsH, hBmax]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr hJ)) hCL.le
  have hpatch : ∀ j, ((D.steps true i).data.rules j).patch ⊆
      ball ((D.steps true i).data.rules j).centre ρ := by
    intro j x hx
    refine CompactReplacementWeights.mem_ball_mono ?_ (hprop.patch j hx)
    refine Nat.ceil_mono ?_
    unfold logarithmic
    have hb1 : 1 ≤ (D.steps true i).data.b := hprop.positive.2.1
    have h2 : 0 ≤ Real.log (D.steps true i).data.b := Real.log_nonneg hb1
    have h3 : Real.log (D.steps true i).data.b ≤ Real.log (max Bmax 1) :=
      Real.log_le_log (by linarith) (hbB.trans (le_max_left _ _))
    gcongr
  -- the sizes of the window, of the selection and of the neighbourhood
  have hAc : A.card ≤ NA := by
    have h1 := card_le_image_ancestor s (by have := hs.2.1; omega) i.succ A
    refine h1.trans (Nat.mul_le_mul (card_le_of_diameter _ hdiam) ?_)
    refine Nat.pow_le_pow_left ?_ 2
    have h2 : s.J - (i.succ : Fin (s.J + 1)).val ≤ depth' := by
      rw [Fin.val_succ]
      omega
    rw [hsL]
    exact Nat.pow_le_pow_right (by have := hs.2.1; omega) h2
  set S := Cal.selectNear (D.steps true i).data A radius with hSdef
  set K := neighbourhood A (2 * radius) with hKdef
  have hSc : S.card ≤ NS := by
    refine (card_selectNear_le hpatch (m := ⌊r.Cmove⌋₊)
      fun x => Nat.le_floor (hprop.labelsAt x)).trans (Nat.mul_le_mul le_rfl ?_)
    exact (card_neighbourhood_le A _).trans (Nat.mul_le_mul hAc le_rfl)
  have hKc : K.card ≤ NK := (card_neighbourhood_le A _).trans (Nat.mul_le_mul hAc le_rfl)
  have hAK : A ⊆ K := by
    intro y hy
    refine mem_nbhd.mpr ⟨y, hy, ?_⟩
    simp [siteDist]
  have hpatchK : ∀ j ∈ S, ((D.steps true i).data.rules j).patch ⊆ K := fun j hj =>
    (patch_subset_of_selectNear hpatch hj).trans (nbhd_mono (by omega))
  -- the two inputs
  have hguard' := (hguard true i.castSucc).1
  have hcv := levelSupport_subset_core D r.t true i.castSucc hv
  have hcv' := levelSupport_subset_core D r.t true i.castSucc hv'
  have hch := mem_chart_of_mem_core hguard' hcv
  have hch' := mem_chart_of_mem_core hguard' hcv'
  set Δ : ℝ := ⨆ x : (Cal.Transition.forward i).inputWindow hs true A (2 * radius),
    ‖(v x.val : Amb s.n) - (v' x.val : Amb s.n)‖ with hΔ
  have hΔ0 : 0 ≤ Δ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hclose : ∀ x, (s.grid hs true i).index x ∈ K →
      ‖(v x : Amb s.n) - (v' x : Amb s.n)‖ ≤ Δ := by
    intro x hx
    rw [← ancestor_step s hs true i x] at hx
    exact le_ciSup (f := fun y : (Cal.Transition.forward i).inputWindow hs true A (2 * radius) =>
      ‖(v y.val : Amb s.n) - (v' y.val : Amb s.n)‖) (Finite.bddAbove_range _)
      ⟨x, mem_inputWindow s hs i A _ x hx⟩
  have h1 := hwin (s.grid hs true i) (D.steps true i).data r.φ r.cDrop r.cPath hf hbB S A K
    hSc hKc hAK hpatchK v v' hcv hch hcv' hch' Δ hΔ0 hclose
  have h2 := hwin (s.grid hs true i) (D.steps true i).data r.φ r.cDrop r.cPath hf hbB S A K
    hSc hKc hAK hpatchK v' v hcv' hch' hcv hch Δ hΔ0
    (fun x hx => (norm_sub_rev _ _).trans_le (hclose x hx))
  change (Bg.tv (windowOf (g := s.grid hs true i) (D.steps true i).data S A v)
    (windowOf (g := s.grid hs true i) (D.steps true i).data S A v')).toReal ≤ Cs * Δ
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCs.le hΔ0) ?_
  unfold Bg.tv
  refine iSup₂_le fun B hBm => ?_
  have a := h1 B hBm
  have b := h2 B hBm
  rcases le_total (windowOf (g := s.grid hs true i) (D.steps true i).data S A v B)
    (windowOf (g := s.grid hs true i) (D.steps true i).data S A v' B) with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]
    exact tsub_le_iff_left.mpr b
  · rw [tsub_eq_zero_of_le h, add_zero]
    exact tsub_le_iff_left.mpr a

end SigmaModel.CalRestrictedLipschitz
