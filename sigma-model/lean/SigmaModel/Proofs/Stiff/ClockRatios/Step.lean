module

public import SigmaModel.Proofs.Stiff.JetStep.Scalar
public import SigmaModel.Proofs.Stiff.JetStep.Pole
public import SigmaModel.Proofs.Stiff.ClockRatios.Lift
import SigmaModel.Proofs.Stiff.ClockExit.JetRecurrence
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# The steps of `ClockRatios`

P2:L2995–3032. The symmetries of the output Hessian, the common ratio as a fixed point, the
reference bound at one level, the recurrence of the jet errors with weights at least one, and the
increment of the strength.
-/

public section

namespace SigmaModel.ClockRatios

open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact SigmaModel.ReferenceJetStep
open Filter MeasureTheory
open scoped Topology ENNReal Matrix

/-! ### Symmetries of the output Hessian -/

/-- A reindexing which preserves an energy near the pole preserves its scalar Hessian. -/
theorem hessian_reindex {s d : ℕ} [NeZero s] (hd : 0 < d)
    {U : Config (Site s s) (d + 1) → ℝ} {K : Matrix (Site s s) (Site s s) ℝ}
    (hK : IsScalarHessian U K) (σ : Site s s ≃ Site s s)
    (he : (fun v => normalizedExtension U (v ∘ σ)) =ᶠ[𝓝 fun _ => (poleSpin d : Amb (d + 1))]
      normalizedExtension U) (x y : Site s s) : K (σ x) (σ y) = K x y := by
  let v : Bg.SpinTangent (poleSpin d) :=
    ⟨transverse d (EuclideanSpace.single ⟨0, hd⟩ 1),
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_pole_transverse _)⟩
  have hv : inner ℝ (v : Amb (d + 1)) (v : Amb (d + 1)) = (1 : ℝ) := by
    change inner ℝ (transverse d _) (transverse d _) = (1 : ℝ)
    rw [inner_transverse, real_inner_self_eq_norm_sq]
    simp
  let Λ : (Site s s → Amb (d + 1)) ≃L[ℝ] (Site s s → Amb (d + 1)) :=
    (LinearEquiv.funCongrLeft ℝ (Amb (d + 1)) σ).toContinuousLinearEquiv
  have h1 := Λ.iteratedFDerivWithin_comp_right (normalizedExtension U) (s := Set.univ)
    uniqueDiffOn_univ (x := fun _ => (poleSpin d : Amb (d + 1))) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  have h2 : normalizedExtension U ∘ Λ =ᶠ[𝓝 fun _ => (poleSpin d : Amb (d + 1))]
      normalizedExtension U := he
  rw [(h2.iteratedFDeriv ℝ 2).eq_of_nhds] at h1
  have h3 := DFunLike.congr_fun h1 fun j => Pi.single (σ (![x, y] j)) (v : Amb (d + 1))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
  have hΛ : (fun j => (Λ : (Site s s → Amb (d + 1)) →L[ℝ] (Site s s → Amb (d + 1)))
      (Pi.single (σ (![x, y] j)) (v : Amb (d + 1)))) =
      fun j => Pi.single (![x, y] j) (v : Amb (d + 1)) := by
    funext j z
    change (Pi.single (σ (![x, y] j)) (v : Amb (d + 1)) : Site s s → Amb (d + 1)) (σ z) = _
    simp only [Pi.single_apply, σ.injective.eq_iff]
  have hc : (Λ fun _ => (poleSpin d : Amb (d + 1))) = fun _ => (poleSpin d : Amb (d + 1)) := rfl
  rw [hΛ, hc] at h3
  have hj (a b : Site s s) : (iteratedFDeriv ℝ 2 (normalizedExtension U)
      (fun _ => (poleSpin d : Amb (d + 1))) fun j => Pi.single (![a, b] j) (v : Amb (d + 1))) =
      K a b := by
    have h := hK (poleSpin d) a b v v
    rw [hv, mul_one] at h
    refine Eq.trans ?_ h
    unfold jet
    congr 1
    funext j
    fin_cases j <;> rfl
  have hσ : (fun j => Pi.single (σ (![x, y] j)) (v : Amb (d + 1)) :
      Fin 2 → Site s s → Amb (d + 1)) =
      fun j => Pi.single (![σ x, σ y] j) (v : Amb (d + 1)) := by
    funext j
    fin_cases j <;> rfl
  rw [hσ, hj, hj] at h3
  exact h3

/-- An energy which is invariant on the chart, or which vanishes, is preserved near the pole. -/
theorem eventually_reindex {s d : ℕ} [NeZero s] {τ : ℝ} {U : Config (Site s s) (d + 1) → ℝ}
    (σ : Site s s ≃ Site s s)
    (h : (0 < τ ∧ ∀ q ∈ chart τ, U (fun x => q (σ x)) = U q) ∨ ∀ q, U q = 0) :
    (fun v => normalizedExtension U (v ∘ σ)) =ᶠ[𝓝 fun _ => (poleSpin d : Amb (d + 1))]
      normalizedExtension U := by
  rcases h with ⟨hτ, hσ⟩ | h0
  · have hmem : (fun _ => (poleSpin d : Amb (d + 1))) ∈
        ambientChart (chart (n := d + 1) (R := s) τ) :=
      CompactLocalCentres.ambientChart_coe _ (fun _ => poleSpin d)
        (fun e => by simpa [chord] using hτ)
    have hopen := CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart (n := d + 1) (R := s) τ)
    filter_upwards [hopen.mem_nhds hmem] with v hv
    obtain ⟨h0, hm⟩ := hv
    have h0' : ∀ x, (v ∘ σ) x ≠ 0 := fun x => h0 (σ x)
    unfold normalizedExtension
    rw [dite_eq_left h0', dite_eq_left h0]
    exact hσ _ hm
  · have hz : normalizedExtension U = fun _ => 0 := by
      funext u
      unfold normalizedExtension
      split_ifs
      · exact h0 _
      · rfl
    rw [hz]

/-- The output vanishes for a non-positive chart radius. -/
theorem output_eq_zero {g : Grid} {d : ℕ} (D : ConditionalData g d) (θ : ℝ)
    (hτ : ¬ 0 < D.tests.τ) (V : Config g.Y (d + 1)) : D.output θ V = 0 := by
  have hempty : (chart D.tests.τ : Set (Config g.X (d + 1))) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
    have h1 := hq ((0, 0), 0)
    have h2 : (0 : ℝ) ≤ chord q ((0, 0), 0) := norm_nonneg _
    linarith
  have h : g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V = 0 := by
    unfold Grid.regularFactor
    rw [hempty, setIntegral_empty]
  change -Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) /
    (θ * D.b) = 0
  rw [h, Real.log_zero, neg_zero, zero_div]

/-- The scalar Hessian of a symmetric output has the symmetries of the square. This holds also for
a non-positive chart radius, where the output vanishes. -/
theorem output_symmetric {g : Grid} {d : ℕ} (hd : 0 < d) (D : ConditionalData g d) (θ : ℝ)
    (hsym : ReferenceSymmetry D.tests.τ (D.output θ))
    {K : Matrix (Site g.coarse g.coarse) (Site g.coarse g.coarse) ℝ}
    (hK : IsScalarHessian (n := d + 1) (X := Site g.coarse g.coarse) (D.output θ) K) :
    (∀ x y, K (reflectSite _ x) (reflectSite _ y) = K x y) ∧
      ∀ x y, K (swapSite _ x) (swapSite _ y) = K x y := by
  obtain ⟨U, hU⟩ : ∃ U : Config (Site g.coarse g.coarse) (d + 1) → ℝ, U = D.output θ :=
    ⟨_, rfl⟩
  have hs : ReferenceSymmetry D.tests.τ U := hU ▸ hsym
  have hk : IsScalarHessian U K := hU ▸ hK
  have h0 (hτ : ¬ 0 < D.tests.τ) : ∀ q, U q = 0 := fun q => by
    rw [hU]
    exact output_eq_zero D θ hτ q
  have key (σ : Site g.coarse g.coarse ≃ Site g.coarse g.coarse)
      (hσ : ∀ q ∈ chart D.tests.τ, U (fun x => q (σ x)) = U q) :
      ∀ x y, K (σ x) (σ y) = K x y := by
    refine hessian_reindex hd hk σ (eventually_reindex (τ := D.tests.τ) σ ?_)
    by_cases hτ : 0 < D.tests.τ
    · exact Or.inl ⟨hτ, hσ⟩
    · exact Or.inr (h0 hτ)
  exact ⟨key (reflectSite _).toEquiv hs.2.1, key (swapSite _).toEquiv hs.2.2⟩

/-! ### The common ratio -/

/-- A continuous map which stays near a number near one has a fixed point near that number. -/
theorem fixed_ratio {f : ℝ → ℝ} {r δ : ℝ} (hf : ContinuousOn f Hist.trialRange)
    (hn : ∀ θ ∈ Hist.trialRange, |f θ - r| ≤ δ) (hr : |r - 1| + δ ≤ 1 / 2) :
    ∃ θ ∈ Hist.trialRange, f θ = θ ∧ |θ - r| ≤ δ := by
  have hmap (θ : ℝ) (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 2) : f θ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have h1 := abs_le.mp (hn θ hθ)
    have h2 := abs_le.mp (le_refl |r - 1|)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := intermediate_value_Icc' (show (1 / 2 : ℝ) ≤ 2 by norm_num)
    (hf.sub continuousOn_id)
  obtain ⟨θ, hθ, h0⟩ := h (show (0 : ℝ) ∈ Set.Icc (f 2 - id 2) (f (1 / 2) - id (1 / 2)) by
    have h1 := (hmap 2 (by constructor <;> norm_num)).2
    have h2 := (hmap (1 / 2) (by constructor <;> norm_num)).1
    constructor <;> simp only [id_eq] <;> linarith)
  have h0' : f θ = θ := sub_eq_zero.mp h0
  refine ⟨θ, hθ, h0', ?_⟩
  have h := hn θ hθ
  rwa [h0'] at h

/-! ### The reference bound -/

/-- A kernel near one member of a reference series is near its free form. -/
theorem reference_near {d : ℕ} {T : DriftSeries d Lattice} {h B t δ : ℝ}
    (S : ScalarSeries T h B) (ht : |t| ≤ 1) {κ : Lattice → ℝ}
    (hκ : Summable fun x => |κ x| * Real.exp (h * stepNorm x)) (hδ : 0 ≤ δ)
    (hn : driftStripNorm (fun y => κ y - S.at_ t y) h ≤ ENNReal.ofReal δ) :
    StripLe h (κ - S.k 0) (δ + 2 * B * |t|) := by
  have h1 : StripLe h (κ - S.at_ t) δ := by
    refine stripLe_of_norm ?_ hδ hn
    refine (hκ.add (S.strip_at ht).summable).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have h2 := h1.add (S.strip_change ht)
  rwa [sub_add_sub_cancel] at h2

/-- The reference bound from the error against one member of the series. -/
theorem reference_bound {d : ℕ} {T : DriftSeries d Lattice} {F : FormClass} {h B t δ CL b : ℝ}
    (S : ScalarSeries T h B) (ht : |t| ≤ 1) {κ κ₀ : Lattice → ℝ}
    (hκ₀ : S.k 0 = κ₀) (hF : IsForm F κ₀)
    (hκ : Summable fun x => |κ x| * Real.exp (h * stepNorm x)) (hz : ∑' x, κ x = 0)
    (hsym : ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x) (hδ : 0 ≤ δ)
    (hn : driftStripNorm (fun y => κ y - S.at_ t y) h ≤ ENNReal.ofReal δ)
    (hle : δ + 2 * B * |t| ≤ CL / b) : ReferenceBound F h CL b κ κ₀ := by
  have h1 := reference_near S ht hκ hδ hn
  rw [hκ₀] at h1
  refine ⟨hF, ?_, hκ, hz, hsym, h1.norm.trans (ENNReal.ofReal_le_ofReal hle)⟩
  have h2 := ((S.strip 0).rate (le_refl h)).summable
  rwa [hκ₀] at h2

/-- A reference bound with a small constant puts the kernel in the neighbourhood of the forms. -/
theorem scalar_of_bound {F : FormClass} {h CL b ε : ℝ} {κ κ₀ : Lattice → ℝ}
    (hb : ReferenceBound F h CL b κ κ₀) (hε : CL / b ≤ ε) : IsDriftScalar F h ε κ := by
  obtain ⟨hF, h0, h1, hz, hsym, hn⟩ := hb
  refine ⟨?_, hz, hsym, κ₀, hF, ?_, hn.trans (ENNReal.ofReal_le_ofReal hε)⟩
  · simpa only [sum_abs_eq] using h1
  · simpa only [sum_abs_eq] using h0

/-! ### The jet errors -/

/-- The recurrence of the jet errors with weights which are at least one. -/
theorem jet_weights (C : ℝ) (hC : 0 < C) :
    ∃ (e : ℕ → ℝ) (t₀ : ℝ), (∀ m, 1 ≤ e m) ∧ 0 < t₀ ∧
    ∀ t θ e₂ : ℝ, 0 < t → t ≤ t₀ → θ ∈ Hist.trialRange → |θ - 1| ≤ C * t →
      0 ≤ e₂ → e₂ ≤ e 2 * t ^ (5 / 2 : ℝ) →
      e₂ / 4 + C * (t * (e 4 * t ^ (3 / 2 : ℝ)) + t ^ 2 * (e 6 * t ^ (1 / 2 : ℝ)) +
          t ^ (5 / 2 : ℝ)) ≤ e 2 * (t / θ) ^ (5 / 2 : ℝ) ∧
      e 4 * t ^ (3 / 2 : ℝ) / 4 + C * (e₂ + t * (e 6 * t ^ (1 / 2 : ℝ)) + t ^ (3 / 2 : ℝ)) ≤
          e 4 * (t / θ) ^ (3 / 2 : ℝ) ∧
      e 6 * t ^ (1 / 2 : ℝ) / 4 + C * (e₂ + e 4 * t ^ (3 / 2 : ℝ) + t ^ (1 / 2 : ℝ)) ≤
          e 6 * (t / θ) ^ (1 / 2 : ℝ) := by
  obtain ⟨a₂, a₄, a₆, t₀, ha₂, ha₄, ha₆, ht₀, _, H⟩ := CompactJetRecurrence.proof C hC
  obtain ⟨lam, hlam⟩ : ∃ l, l = 1 + a₂⁻¹ + a₄⁻¹ + a₆⁻¹ := ⟨_, rfl⟩
  have i₂ := inv_pos.2 ha₂
  have i₄ := inv_pos.2 ha₄
  have i₆ := inv_pos.2 ha₆
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hw {a : ℝ} (ha : 0 < a) (h : a⁻¹ ≤ lam) : 1 ≤ lam * a := by
    have := mul_le_mul_of_nonneg_right h ha.le
    rwa [inv_mul_cancel₀ ha.ne'] at this
  let e : ℕ → ℝ := fun m =>
    if m = 2 then lam * a₂ else if m = 4 then lam * a₄ else if m = 6 then lam * a₆ else 1
  refine ⟨e, t₀, fun m => ?_, ht₀, fun t θ e₂ ht htt hθ hθ1 he₂ he₂le => ?_⟩
  · simp only [e]
    split_ifs
    · exact hw ha₂ (by linarith)
    · exact hw ha₄ (by linarith)
    · exact hw ha₆ (by linarith)
    · exact le_rfl
  have h2 : e 2 = lam * a₂ := by simp [e]
  have h4 : e 4 = lam * a₄ := by simp [e]
  have h6 : e 6 = lam * a₆ := by simp [e]
  rw [h2, h4, h6]
  rw [h2] at he₂le
  obtain ⟨u₂, hu₂⟩ : ∃ u, u = e₂ / lam := ⟨_, rfl⟩
  have he : e₂ = lam * u₂ := by rw [hu₂]; field_simp
  have hu0 : 0 ≤ u₂ := by rw [hu₂]; positivity
  have hu : u₂ ≤ a₂ * t ^ (5 / 2 : ℝ) := by
    rw [hu₂, div_le_iff₀ hlam0]
    exact he₂le.trans_eq (by ring)
  have p5 : 0 ≤ t ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have p3 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have p1 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  obtain ⟨r₂, r₄, r₆⟩ := H t θ u₂ (a₄ * t ^ (3 / 2 : ℝ)) (a₆ * t ^ (1 / 2 : ℝ)) _ _ _ ht htt
    hθ.1 hθ.2 hθ1 hu0 (mul_nonneg ha₄.le p3) (mul_nonneg ha₆.le p1) hu le_rfl le_rfl le_rfl
    le_rfl le_rfl
  have scale {X p : ℝ} (hp : 0 ≤ C * p) : C * (lam * X + p) ≤ lam * (C * (X + p)) := by
    have := mul_le_mul_of_nonneg_right hlam1 hp
    nlinarith
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left r₂ hlam0.le
    rw [← mul_assoc lam a₂] at h
    refine le_trans ?_ h
    have s := scale (X := t * (a₄ * t ^ (3 / 2 : ℝ)) + t ^ 2 * (a₆ * t ^ (1 / 2 : ℝ)))
      (mul_nonneg hC.le p5)
    refine le_of_eq_of_le (b := lam * u₂ / 4 + C * (lam * (t * (a₄ * t ^ (3 / 2 : ℝ)) +
      t ^ 2 * (a₆ * t ^ (1 / 2 : ℝ))) + t ^ (5 / 2 : ℝ))) (by ring) ?_
    exact (add_le_add_right s _).trans_eq (by ring)
  · have h := mul_le_mul_of_nonneg_left r₄ hlam0.le
    rw [← mul_assoc lam a₄] at h
    refine le_trans ?_ h
    have s := scale (X := u₂ + t * (a₆ * t ^ (1 / 2 : ℝ))) (mul_nonneg hC.le p3)
    refine le_of_eq_of_le (b := lam * (a₄ * t ^ (3 / 2 : ℝ)) / 4 +
      C * (lam * (u₂ + t * (a₆ * t ^ (1 / 2 : ℝ))) + t ^ (3 / 2 : ℝ))) (by ring) ?_
    exact (add_le_add_right s _).trans_eq (by ring)
  · have h := mul_le_mul_of_nonneg_left r₆ hlam0.le
    rw [← mul_assoc lam a₆] at h
    refine le_trans ?_ h
    have s := scale (X := u₂ + a₄ * t ^ (3 / 2 : ℝ)) (mul_nonneg hC.le p1)
    refine le_of_eq_of_le (b := lam * (a₆ * t ^ (1 / 2 : ℝ)) / 4 +
      C * (lam * (u₂ + a₄ * t ^ (3 / 2 : ℝ)) + t ^ (1 / 2 : ℝ))) (by ring) ?_
    exact (add_le_add_right s _).trans_eq (by ring)

/-! ### The increment of the strength -/

/-- The increment of the strength from the ratio and the coefficients of the trajectory. -/
theorem increment_bound {α ζ γ B ρn t b θ X : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hbt : b * t = 1)
    (hb : 0 ≤ b) (hrate : |α + γ| + |ζ + γ / (2 * Real.pi)| ≤ B * ρn)
    (hθ : |θ - driftCoupling α ζ t| ≤ X * t ^ (5 / 2 : ℝ)) :
    |θ * b - b + γ + γ / (2 * Real.pi * b)| ≤ B * ρn + X * t ^ (3 / 2 : ℝ) := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hbt
    exact zero_ne_one hbt
  have htb : t = b⁻¹ := eq_inv_of_mul_eq_one_right hbt
  have hsplit : θ * b - b + γ + γ / (2 * Real.pi * b) =
      (α + γ) + (ζ + γ / (2 * Real.pi)) * t + b * (θ - driftCoupling α ζ t) := by
    rw [htb, driftCoupling]
    field_simp
    ring
  have h32 : b * t ^ (5 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, ← mul_assoc,
      hbt, one_mul]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) hrate)
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right (abs_nonneg _) ht1
  · rw [abs_mul, abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left hθ hb).trans_eq ?_
    rw [← h32]
    ring

end SigmaModel.ClockRatios
