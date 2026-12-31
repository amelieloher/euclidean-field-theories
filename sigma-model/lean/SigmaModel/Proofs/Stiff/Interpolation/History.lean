module

public import SigmaModel.Proofs.Stiff.Interpolation.Core
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# ConditionalInterpolation: the history factor
The logarithm of the history partition at one coarse field, P2:L2497–2510, as a function
of the site variables: it is smooth and its gradient and Hessian are exponentially small.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Set Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumComparison
open scoped Topology

variable {g : Grid} {d : ℕ}

/-- `log Z` at the spins built from the site variables. -/
@[expose] noncomputable def histLog (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (z : EuclidCoords g.X d) : ℝ :=
  Real.log (normalizedExtension (fun q => D.Z (q, V)) (D.q V E z))

/-- The history factor as a function of the ambient spins. -/
private theorem history_ambient {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : FieldData D V E) {Ch ch vh : ℝ} (hCh : 0 ≤ Ch) (hvh : 0 ≤ vh)
    (hH : D.HistoryControl Ch ch vh) (hV : V ∈ chart (4 * D.tests.τ)) :
    ∃ H : (g.X → Amb (d+1)) → ℝ,
      (∀ z, histLog D V E z = H (D.q V E z)) ∧
      (∀ z, ContDiffAt ℝ (⊤ : ℕ∞) H (D.q V E z)) ∧
      (∀ z x (a : Amb (d+1)),
        |fderiv ℝ H (D.q V E z) (Pi.single x a)| ≤ Ch * Real.exp (-ch * D.b) * ‖a‖) ∧
      ∀ z x y (a a' : Amb (d+1)),
        |fderiv ℝ (fderiv ℝ H) (D.q V E z) (Pi.single x a) (Pi.single y a')| ≤
          Ch * Real.exp (-ch * D.b) * Real.exp (-vh * siteDist (g.index x) (g.index y)) *
            ‖a‖ * ‖a'‖ := by
  obtain ⟨-, hsm, hpos, -, hjet⟩ := hH
  set S : Set (Config (g.X ⊕ g.Y) (d+1)) := splitState ⁻¹' D.HistoryDomain with hS
  set Λ : (g.X ⊕ g.Y → Amb (d+1)) → ℝ :=
    normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) with hΛdef
  have hSo : IsOpen S := by
    refine IsOpen.preimage ?_ ((CompactLocalCentres.isOpen_chart _).prod
      (CompactLocalCentres.isOpen_chart _))
    exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun y => continuous_apply (Sum.inr y))
  have hSa := CompactLocalCentres.isOpen_ambientChart S hSo
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ (ambientChart S) := by
    have hZ : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (D.Z ∘ splitState))
        (ambientChart S) := hsm
    refine (hZ.log fun P hP => ?_).congr fun P hP => ?_
    · obtain ⟨hn, hm⟩ := hP
      rw [nExt_of_ne _ hn]
      exact (hpos _ hm).ne'
    · obtain ⟨hn, -⟩ := hP
      rw [hΛdef, nExt_of_ne _ hn, nExt_of_ne _ hn]
      rfl
  let ι : (g.X → Amb (d+1)) →L[ℝ] (g.X ⊕ g.Y → Amb (d+1)) :=
    ContinuousLinearMap.pi fun i => Sum.elim
      (fun x => (ContinuousLinearMap.proj x : (g.X → Amb (d+1)) →L[ℝ] Amb (d+1)))
      (fun _ => 0) i
  let a0 : g.X ⊕ g.Y → Amb (d+1) := Sum.elim 0 fun y => (V y : Amb (d+1))
  let aff : (g.X → Amb (d+1)) → g.X ⊕ g.Y → Amb (d+1) := fun Q => a0 + ι Q
  have haff : ∀ Q, aff Q = Sum.elim Q fun y => (V y : Amb (d+1)) := fun Q => by
    funext i
    rcases i with x | y
    · simp [aff, a0, ι]
    · simp [aff, a0, ι]
  have haffs : ContDiff ℝ 2 aff := contDiff_const.add ι.contDiff
  have haffd : fderiv ℝ aff = fun _ => ι := by
    funext Q
    exact (ι.hasFDerivAt.const_add a0).fderiv
  have hι : ∀ x (a : Amb (d+1)), ι (Pi.single x a) = Pi.single (Sum.inl x) a := by
    intro x a
    funext i
    rcases i with x' | y
    · change (Pi.single x a : g.X → Amb (d+1)) x' = _
      by_cases hx : x' = x
      · subst hx
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (fun hc => hx (Sum.inl.inj hc))]
    · change (0 : Amb (d+1)) = _
      rw [Pi.single_eq_of_ne Sum.inr_ne_inl]
  -- the base point of a configuration of site variables
  have hbase : ∀ z, ∃ r : Config g.X (d+1) × Config g.Y (d+1),
      r ∈ D.HistoryDomain ∧ (∀ x, (r.1 x : Amb (d+1)) = D.q V E z x) ∧ r.2 = V ∧
      aff (D.q V E z) = (fun i => (joinState r i : Amb (d+1))) ∧
      aff (D.q V E z) ∈ ambientChart S := by
    intro z
    let w : Config g.X (d+1) := fun x => ⟨D.q V E z x, by
      rw [mem_sphere_zero_iff_norm]; exact h.unit z x⟩
    obtain ⟨hw, -⟩ := h.inside z w fun _ => rfl
    have hmem : (w, V) ∈ D.HistoryDomain :=
      ⟨fun e => (hw e).trans (by linarith [h.tau_pos]), hV⟩
    have heq : aff (D.q V E z) = fun i => (joinState (w, V) i : Amb (d+1)) := by
      rw [haff]
      funext i
      rcases i with x | y <;> rfl
    refine ⟨(w, V), hmem, fun _ => rfl, rfl, heq, ?_⟩
    have hn : ∀ i, aff (D.q V E z) i ≠ 0 := fun i => by
      rw [heq]
      exact norm_ne_zero_iff.mp (by simp)
    refine ⟨hn, ?_⟩
    have : (fun i => unitSpin (aff (D.q V E z) i) (hn i)) = joinState (w, V) := by
      funext i
      refine Subtype.ext ?_
      change hat (aff (D.q V E z) i) = _
      rw [congrFun heq i]
      exact hat_coe _
    rw [this]
    change splitState (joinState (w, V)) ∈ D.HistoryDomain
    exact hmem
  have hΛat : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) Λ (aff (D.q V E z)) := fun z => by
    obtain ⟨r, -, -, -, -, hm⟩ := hbase z
    exact hΛ.contDiffAt (hSa.mem_nhds hm)
  have hΛ2 : ∀ z, ContDiffAt ℝ 2 Λ (aff (D.q V E z)) := fun z =>
    (hΛat z).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiam : ∀ {m : ℕ} (I : Fin m → g.X ⊕ g.Y),
      Real.exp (-ch * D.b - vh * diameter (blockLabel g ∘ I)) ≤ Real.exp (-ch * D.b) := by
    intro m I
    exact Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hvh (Nat.cast_nonneg _)))
  have hscale : ∀ a : Amb (d+1), ∃ b : Amb (d+1), ‖b‖ ≤ 1 ∧ a = ‖a‖ • b := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp, by simp⟩
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    exact ⟨‖a‖⁻¹ • a, by simp [norm_smul, hn], by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  refine ⟨fun Q => Λ (aff Q), ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨r, -, hr1, hr2, heq, hm⟩ := hbase z
    have hq : ∀ x, D.q V E z x ≠ 0 := fun x => norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
    obtain ⟨hn, -⟩ := hm
    unfold histLog
    change _ = Λ (aff (D.q V E z))
    rw [nExt_of_ne _ hq, hΛdef, nExt_of_ne _ hn]
    have : splitState (fun i => unitSpin (aff (D.q V E z) i) (hn i)) =
        (fun x => unitSpin (D.q V E z x) (hq x), V) := by
      refine Prod.ext (funext fun x => Subtype.ext ?_) (funext fun y => Subtype.ext ?_)
      · change hat (aff (D.q V E z) (Sum.inl x)) = hat (D.q V E z x)
        rw [haff]
        rfl
      · change hat (aff (D.q V E z) (Sum.inr y)) = _
        rw [haff]
        exact hat_coe (V y)
    change _ = Real.log (D.Z (splitState _))
    rw [this]
  · intro z
    exact (hΛat z).comp (D.q V E z) (f := aff)
      (contDiff_const.add ι.contDiff).contDiffAt
  · intro z x a
    obtain ⟨r, hr, -, -, heq, -⟩ := hbase z
    obtain ⟨b, hb, hab⟩ := hscale a
    have h1 := (hjet r hr 1 ![Sum.inl x] ![b] ⟨le_rfl, Or.inl (by norm_num)⟩
      (fun i => by fin_cases i; exact hb)).1
    have h2 : Hist.jointJet (fun r => Real.log (D.Z r)) r ![Sum.inl x] ![b] =
        fderiv ℝ (fun Q => Λ (aff Q)) (D.q V E z) (Pi.single x b) := by
      rw [first_comp ((hΛ2 z).differentiableAt (by simp)) (haffs.differentiable (by simp) _),
        haffd]
      unfold Hist.jointJet jet
      rw [iteratedFDeriv_one_apply, ← heq, hι]
      rfl
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (hdiam _) hCh)
    conv_lhs => rw [hab]
    have hs : (Pi.single x (‖a‖ • b) : g.X → Amb (d+1)) = ‖a‖ • Pi.single x b := by
      convert Pi.single_smul (f := fun _ : g.X => Amb (d+1)) x ‖a‖ b
    rw [hs, map_smul, smul_eq_mul, abs_mul, abs_norm, mul_comm (Ch * _)]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  · intro z x y a a'
    obtain ⟨r, hr, -, -, heq, -⟩ := hbase z
    obtain ⟨b, hb, hab⟩ := hscale a
    obtain ⟨b', hb', hab'⟩ := hscale a'
    have h1 := (hjet r hr 2 ![Sum.inl x, Sum.inl y] ![b, b']
      ⟨by norm_num, Or.inl (by norm_num)⟩
      (fun i => by
        fin_cases i
        · exact hb
        · exact hb')).1
    have h2 : Hist.jointJet (fun r => Real.log (D.Z r)) r ![Sum.inl x, Sum.inl y] ![b, b'] =
        fderiv ℝ (fderiv ℝ (fun Q => Λ (aff Q))) (D.q V E z) (Pi.single x b)
          (Pi.single y b') := by
      rw [second_comp (hΛ2 z) haffs, haffd]
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero]
      unfold Hist.jointJet jet
      rw [iteratedFDeriv_two_apply, ← heq, hι, hι]
      rfl
    rw [h2] at h1
    have h3 : |fderiv ℝ (fderiv ℝ (fun Q => Λ (aff Q))) (D.q V E z) (Pi.single x b)
          (Pi.single y b')| ≤
        Ch * Real.exp (-ch * D.b) * Real.exp (-vh * siteDist (g.index x) (g.index y)) := by
      refine h1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr
        (CompactLocalCentres.siteDist_le_diameter
          (blockLabel g ∘ ![Sum.inl x, Sum.inl y]) 0 1)) hvh
      change vh * (siteDist (g.index x) (g.index y) : ℝ) ≤ _ at this
      linarith
    conv_lhs => rw [hab, hab']
    have hs : (Pi.single x (‖a‖ • b) : g.X → Amb (d+1)) = ‖a‖ • Pi.single x b := by
      convert Pi.single_smul (f := fun _ : g.X => Amb (d+1)) x ‖a‖ b
    have hs' : (Pi.single y (‖a'‖ • b') : g.X → Amb (d+1)) = ‖a'‖ • Pi.single y b' := by
      convert Pi.single_smul (f := fun _ : g.X => Amb (d+1)) y ‖a'‖ b'
    rw [hs, hs']
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      (norm_nonneg _)).trans_eq ?_
    ring

/-- The bounds of the history factor in the site variables. -/
theorem history_bounds {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) {Ch ch vh K : ℝ} (hCh : 0 ≤ Ch) (hvh : 0 ≤ vh)
    (hH : D.HistoryControl Ch ch vh) (hV : V ∈ chart (4 * D.tests.τ)) (hK : 0 ≤ K)
    (hK1 : ∀ u : Amb d, ‖fderiv ℝ (heightChart D.trunc D.tests.τ) u‖ ≤ K)
    (hK2 : ∀ u : Amb d, ‖fderiv ℝ (fderiv ℝ (heightChart D.trunc D.tests.τ)) u‖ ≤ K) :
    ContDiff ℝ (⊤ : ℕ∞) (histLog D V E) ∧
    (∀ z x (v : Amb d), |fderiv ℝ (histLog D V E) z (ins x v)| ≤
      Ch * Real.exp (-ch * D.b) * (2 * K) * ‖v‖) ∧
    ∀ z x y (v v' : Amb d), |fderiv ℝ (fderiv ℝ (histLog D V E)) z (ins x v) (ins y v')| ≤
      Ch * Real.exp (-ch * D.b) * (4 * K ^ 2 + 2 * K) *
        Real.exp (-vh * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖v'‖ := by
  obtain ⟨H, hrep, hs, h1, h2⟩ := history_ambient h hCh hvh hH hV
  choose e he using fun x => (h.frame x).2.1
  let e' : g.X → Amb d →L[ℝ] Amb (d+1) := fun x => (e x).toContinuousLinearMap
  have hsp : ∀ z, spins D.trunc (D.pred V) e' D.tests.τ z = D.q V E z := by
    intro z
    funext x
    change _ = spinAt (D.pred V x) (E x) _
    rw [he x]
    change Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (siteL x z)‖^2) • D.pred V x +
      e x (cutCoord D.trunc D.tests.τ (siteL x z)) = _
    rw [siteL_apply]
    rfl
  have hfun : histLog D V E = fun z => H (spins D.trunc (D.pred V) e' D.tests.τ z) := by
    funext z
    rw [hsp, hrep]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (histLog D V E) := by
    rw [hfun]
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    refine ContDiffAt.comp z (g := H) (f := spins D.trunc (D.pred V) e' D.tests.τ) ?_
      (spins_smooth D.trunc (D.pred V) e' h.tau_pos h.tau_lt).contDiffAt
    rw [hsp]
    exact hs z
  have hchain := fun z => spins_chain D.trunc (D.pred V) e' h.tau_pos h.tau_lt
    (fun x => pred_unit h.frame x) (fun x w => (e x).norm_map w) hK hK1 hK2 H z
    (by rw [hsp]; exact (hs z).of_le (WithTop.coe_le_coe.mpr le_top))
    (β := Ch * Real.exp (-ch * D.b)) (by positivity)
    (fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun x => by simp [siteDist])
    (fun x a => by rw [hsp]; exact h1 z x a)
    (fun x y a a' => by rw [hsp]; exact h2 z x y a a')
  refine ⟨hsm, fun z x v => ?_, fun z x y v v' => ?_⟩
  · rw [hfun]
    exact (hchain z).1 x v
  · rw [hfun]
    exact (hchain z).2 x y v v'

/-- The history factor depends on each site variable through the truncated coordinate only. -/
theorem history_saturated (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hτ : 0 < D.tests.τ) (z w : EuclidCoords g.X d)
    (h : ∀ x, euclidSite z x = euclidSite w x ∨
      (D.tests.τ < ‖euclidSite z x‖ ∧ D.tests.τ < ‖euclidSite w x‖)) :
    histLog D V E z = histLog D V E w := by
  have hq : D.q V E z = D.q V E w := by
    funext x
    unfold ConditionalData.q
    rcases h x with hx | ⟨hz, hw⟩
    · rw [hx]
    · rw [cut_eq_zero D.trunc hτ (by linarith), cut_eq_zero D.trunc hτ (by linarith)]
  unfold histLog
  rw [hq]

end SigmaModel.ConditionalInterpolation
