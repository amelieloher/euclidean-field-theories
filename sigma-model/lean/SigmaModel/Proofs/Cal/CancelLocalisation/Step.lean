module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Geometry
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Gap.GradStepData

/-!
# The tail of one residual field around the prediction, P2:L4891 (for
`CalCancelLocalisation`)

The conditional data of one step, the convexity and the tail of its modified laws and
the cubic minimum give the concentration of the residual field.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Grad

/-- The residual field of one set of conditional data concentrates on the prediction. -/
theorem step_tail {g : Grid} {d : ℕ} (hd : 2 ≤ d) (W : ConditionalData g d)
    {c B a csp M' pw Cc ac Ch ch vh M₀ cs Cs τ δ : ℝ} {Ader : ℕ → ℝ} {j : ℕ}
    (hin : W.Input c B a csp M' pw Cc ac Ch ch vh (fun _ => M₀) Ader j)
    (hc : 0 < c) (hB : 0 < B) (hcs : 0 < cs) (hcsa : cs ≤ a) (hL : 10 ≤ g.L) (hvh : 0 ≤ vh)
    (hτ : W.tests.τ = τ) (hδ : 0 < δ) (hδτ : δ ≤ τ/16) (hτ4 : τ ≤ 1/4)
    (hσ : W.tests.σ ≤ τ/128) (hCc : 0 < Cc) (hac : 0 < ac)
    (hτm : Cc * (4*CompactMargins.expMass ac + (4*CompactMargins.expMass ac)^2) * τ < 1/64)
    (hbpos : 0 < W.b) (V : Config g.Y (d+1)) (hVδ : ∀ e, chord V e ≤ 3*δ)
    (htr : ∀ (x : g.X) μ,
      ‖W.pred V (x + step g.fine g.fine μ) - W.pred V x‖ ≤ W.tests.τ/100)
    (hcentre : ∀ U : Config g.Y (d+1), (∀ e, chord U e ≤ 2*τ) →
      (∀ x, ‖(W.centres U x : Amb (d+1)) - U (g.index x)‖ ≤ 1/4) ∧
      ∀ x μ, ‖(W.centres U (x + step g.fine g.fine μ) : Amb (d+1)) - W.centres U x‖ ≤ τ/4)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict W.φ W.incoming.K V x‖)
    (E : g.X → Amb d → Amb (d+1)) (hE : Stiff.IsFrame (W.pred V) E)
    (zstar : EuclidCoords g.X d) (hzmin : ∀ z, W.W V E zstar ≤ W.W V E z)
    (hz : ∀ x, ‖euclidSite zstar x‖ ≤ τ/32)
    (hconv : EuclidPotential (W.W V E) (cs/(g.L:ℝ)^2))
    (hinv : ConditionalInverseBound W.b cs Cs (W.W V E))
    {N₀ : ℕ} {CL cL K CT α₀ Cm : ℝ}
    (hN : ∀ m ≥ N₀, EuclidPotential (W.WM V E m) (cs/(g.L:ℝ)^2) ∧
      IsProbabilityMeasure (euclidLaw W.b (W.WM V E m)) ∧
      ∀ x u, 0 ≤ u → euclidLaw W.b (W.WM V E m) {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-cL * W.b * u^2)))
    (hα₀ : 0 < α₀) (hCm : 0 < Cm)
    (htm : GradRegularInput W (fun _ => M₀) M' pw cs (max B Cs) (min c cs) csp V E →
      ∃ z' : EuclidCoords g.X d, (∀ z, W.W V E z ≤ W.W V E z' → z = z') ∧
        ∀ x, ‖euclidSite z' x‖ ≤
          Cm * edgeAverage α₀ (Bg.ambientConfig V) (g.index x)^3)
    (hCL : 0 ≤ CL) (hK : 0 < K)
    (hCT : max (max CL (2*Cm*(CompactMargins.expMass α₀*28)^3)) 1 ≤ CT)
    (hspin : ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ (T : Amb (d+1)) (f : Amb d →ₗᵢ[ℝ] Amb (d+1)),
      ‖T‖ = 1 → (∀ u, inner ℝ T (f u) = 0) → ∀ z : Amb d, ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt T f (cutCoord W.trunc τ y)) A z ∧
        ∀ v, inner ℝ (spinAt T f (cutCoord W.trunc τ z)) (A v) = 0 ∧ ‖A v‖ ≤ K*‖v‖) :
    IsProbabilityMeasure (compactResidual W V) ∧
    ∀ x, compactResidual W V {q | δ/16 + CT*δ^3 < ‖(q x : Amb (d+1)) - W.pred V x‖} ≤
      ENNReal.ofReal (CT * Real.exp (-(cL/(K^2*256)) * W.b * δ^2)) := by
  have hleg : g.Legal := hin.1
  have hφ : IsBump W.φ := hin.2.1
  have htv : W.tests.Valid := hin.2.2.1
  have hτ0 : 0 < τ := by linarith
  have h3δ : 3*δ ≤ τ := by linarith
  have hVτ : V ∈ chart τ := fun e => (hVδ e).trans_lt (by linarith)
  have hV2 : V ∈ chart (2*W.tests.τ) := fun e => (hVτ e).trans_le (by rw [hτ]; linarith)
  have hVc := hcentre V (fun e => (hVδ e).trans (by linarith))
  obtain ⟨e, he⟩ := DelResidualBridge.exists_frames (W.centres V)
  have Hset : DiskRepresentation.Setting W V e :=
    DelResidualBridge.setting_of hleg hL hφ he htv
      (by rw [hτ]; exact hτ4) (by rw [hτ]; exact hσ) hbpos
      (fun e => (hVτ e).trans_le (by rw [hτ]; linarith)) hVc.1
      (by rw [hτ]; exact hVc.2) hin.2.2.2.2.2.1.1 ⟨Ch, ch, vh, hvh, hin.2.2.2.2.2.2.2.2⟩
  refine ⟨DelResidualBridge.isProbabilityMeasure_compactResidual Hset, fun x => ?_⟩
  have hfield := unit_fields W V E hE (by rw [hτ]; exact hτ0) (by rw [hτ]; linarith) htr
  have hsLpos : 0 < g.L := by omega
  have hreginput := regular_input W hin hc hB hcs hcsa hsLpos V E hE hfield
    (fun Y => CompactGridFacts.Q_sum hφ hleg hL Y) hpred hconv hinv
  obtain ⟨z', hz'u, hz'b⟩ := htm hreginput
  have hzz : zstar = z' := hz'u zstar (hzmin z')
  have hzcube : ∀ y, ‖euclidSite zstar y‖ ≤ Cm*(CompactMargins.expMass α₀*28)^3*δ^3 := by
    intro y
    have hE7 := edgeAverage_le hα₀ (show 0 ≤ 4*δ by positivity) (Bg.ambientConfig V)
      (fun a b hab => GradCoordinateMoments.norm_sub_le_of_chart (show 0 ≤ 4*δ by positivity)
        (V := V) (fun e => (hVδ e).trans_lt (by linarith)) a b hab.le) (g.index y)
    rw [hzz]
    refine (hz'b y).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (GradCoordinateMoments.edgeAverage_nonneg _ _ _) (hE7.trans_eq (by ring)) 3) hCm.le
  have hchart : ∀ U ∈ chart (2*W.tests.τ), ∀ q : Config g.X (d+1),
      (∀ y, residualChord q (W.centres U) y ≤ 2*W.tests.σ) → q ∈ chart (W.tests.τ/2) := by
    intro U hU q hq b
    have hb' := (hcentre U (fun e => (hU e).le.trans_eq (by rw [hτ]))).2 b.1 b.2
    have q1 : ‖(q b.1 : Amb (d+1)) - W.centres U b.1‖ ≤ 2*W.tests.σ := hq b.1
    have q2 : ‖(q b.tip : Amb (d+1)) - W.centres U b.tip‖ ≤ 2*W.tests.σ := hq b.tip
    change ‖(W.centres U b.tip : Amb (d+1)) - W.centres U b.1‖ ≤ τ/4 at hb'
    rw [norm_sub_rev] at q2 hb'
    have s1 := norm_sub_le_norm_sub_add_norm_sub (q b.1 : Amb (d+1))
      (W.centres U b.1 : Amb (d+1)) (q b.tip : Amb (d+1))
    have s2 := norm_sub_le_norm_sub_add_norm_sub (W.centres U b.1 : Amb (d+1))
      (W.centres U b.tip : Amb (d+1)) (q b.tip : Amb (d+1))
    change ‖(q b.1 : Amb (d+1)) - q b.tip‖ < W.tests.τ/2
    linarith
  have hclose : ∀ y, ‖(W.centres V y : Amb (d+1)) - W.pred V y‖ + 2*W.tests.σ <
      W.tests.τ/32 := by
    intro y
    obtain ⟨Sstar, hc'⟩ := hin.2.2.2.2.2.2.2.1
    exact Gap.centre_guard hc' hCc hac (hτ.symm ▸ hτ0) (by rw [hτ]; linarith)
      (by rw [hτ]; exact hτm) (by rw [hτ]; exact hσ) (by rwa [hτ]) y
  have hR : Cm*(CompactMargins.expMass α₀*28)^3*δ^3 ≤ CT/2*δ^3 := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ.le 3)
    have h3 : 2*Cm*(CompactMargins.expMass α₀*28)^3 ≤ CT :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hCT)
    linarith
  have hzτ : ∀ y, ‖euclidSite zstar y‖ ≤ W.tests.τ/32 := fun y => by
    rw [hτ]
    exact hz y
  have hsmall : ∀ y, ‖euclidSite zstar y‖ ≤ min (CT/2*δ^3) 1 := fun y =>
    le_min ((hzcube y).trans hR) ((hz y).trans (by linarith))
  have hsLR : (0:ℝ) < g.L := by exact_mod_cast hsLpos
  have ht := tail_from_pred hd hin hchart hV2 Hset hE hclose
    (by rw [hτ]; linarith) (div_pos hcs (pow_pos hsLR 2)) (fun m hm => (hN m hm).1) hzτ hCL hK
    hspin (fun m hm => (hN m hm).2) hsmall (min_le_right _ _)
    (show 2*min (CT/2*δ^3) 1 ≤ CT*δ^3 by linarith [min_le_left (CT/2*δ^3) 1]) x (δ/16)
    (by positivity)
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  have hCT0 : 0 ≤ CT := zero_le_one.trans ((le_max_right _ _).trans hCT)
  refine mul_le_mul ((le_max_left _ _).trans ((le_max_left _ _).trans hCT)) (le_of_eq ?_)
    (Real.exp_nonneg _) hCT0
  congr 1
  field_simp
  ring

end SigmaModel.CalCancelLocalisation
