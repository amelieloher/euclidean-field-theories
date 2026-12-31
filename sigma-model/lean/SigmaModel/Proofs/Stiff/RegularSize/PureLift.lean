module

public import SigmaModel.Proofs.Stiff.RegularSize.LiftByOrder
public import SigmaModel.Proofs.Stiff.RegularSize.CoarseSlices
public import SigmaModel.Proofs.Stiff.RegularSize.LeadingTerm

/-! # Separating the first-jet contraction in a pure observation derivative
(P2:L2654–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor SpinLiftJets Filter

/-- The first derivative of the fine read in a coarse direction keeps the
same ambient normalization as the observation jet. -/
theorem fine_read_first_coarse {K : Consts} {d : ℕ} (P : Pt K d)
    (h : ContDiffAt ℝ 1 (fun p : P.Par => fun x => P.qx x p) P.p₀)
    (Y : P.g.Y) (v : Amb (d+1)) (x : P.g.X) :
    fderiv ℝ (fun p : P.Par => fun x => P.qx x p) P.p₀ (Pi.single Y v, 0) x =
      jet (fun V' => P.D.q V' (P.D.localFrame P.V P.E V') P.z x) P.V ![Y] ![v] := by
  let u : P.g.Y → Amb (d+1) := fun Y => P.V Y
  let f := fun p : P.Par => fun x => P.qx x p
  let S := fun V' => P.D.q V' (P.D.localFrame P.V P.E V') P.z x
  let p := (u,P.z)
  let L : (P.g.X → Amb (d+1)) →L[ℝ] Amb (d+1) := ContinuousLinearMap.proj x
  have hL : ContDiffAt ℝ 1 (fun p => P.qx x p) p := L.contDiff.contDiffAt.comp p h
  have he : normalizedExtension S =ᶠ[nhds u] (fun w => P.qx x (w,P.z)) := by
    have hnear : ∀ᶠ w : P.g.Y → Amb (d+1) in nhds u, ∀ Y, w Y ≠ 0 := by
      rw [Filter.eventually_all]
      intro Y
      exact (continuous_apply Y).continuousAt.eventually_ne
        (norm_ne_zero_iff.mp (by simp [u]))
    filter_upwards [hnear] with w hw
    rw [normalizedExtension, dite_eq_left hw]
    exact q_unit_eq P (w,P.z) hw x
  have hs := iteratedFDeriv_frozen_second hL (fun _ : Fin 1 => Pi.single Y v)
  rw [← (he.iteratedFDeriv ℝ 1).eq_of_nhds, iteratedFDeriv_one_apply,
    iteratedFDeriv_one_apply] at hs
  have hJ : fderiv ℝ (normalizedExtension S) u (Pi.single Y v) = jet S P.V ![Y] ![v] := by
    unfold jet
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [hJ] at hs
  change fderiv ℝ f p (Pi.single Y v, 0) x = jet S P.V ![Y] ![v]
  have hh : fderiv ℝ (fun p => P.qx x p) p = L.comp (fderiv ℝ f p) := by
    change fderiv ℝ (L ∘ f) p = _
    have hd : DifferentiableAt ℝ f p := h.differentiableAt (by norm_num)
    rw [fderiv_comp p L.differentiableAt hd, L.fderiv]
  rw [hh] at hs
  exact hs.symm

/-- The non-atomic part of the pulled-back pure jet only uses smaller orders. -/
theorem pure_lift_lower_terms {K : Consts} (d : ℕ) (hr : 0 < K.r) :
    ∃ C ≥ 0, ∀ P : Pt K d, 1 ≤ P.m → P.m ≤ 8 →
      ∀ (I : Fin P.m → P.g.Y), (∀ i, P.I i = .inr (I i)) →
      ∀ (F : Config P.g.X (d+1) → ℝ) (q : Config P.g.X (d+1)),
      (∀ x, (q x : Amb (d+1)) = P.qx x P.p₀) →
      ContDiffAt ℝ P.m (normalizedExtension F) (fun y => (q y : Amb (d+1))) →
      ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ k, 1 ≤ k → k < P.m → ∀ (Z : Fin k → P.g.X) (u : Fin k → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ C₀ * Real.exp (-(K.r/8) * diameter (P.g.index ∘ Z))) →
      let J (i : Fin P.m) (x : P.g.X) :=
        jet (fun V' => P.D.q V' (P.D.localFrame P.V P.E V') P.z x) P.V
          ![I i] ![(P.v i).2]
      let M := C * ((P.g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16))
      |conditionalJet (P.D.spinLift P.V P.E (fun r => F r.1)) P.V P.z P.I P.v -
        iteratedFDeriv ℝ P.m (normalizedExtension F) (fun y => (q y : Amb (d+1))) J| ≤
        C₀ * ((Fintype.card (OrderedFinpartition P.m) : ℝ)*(1+M)^P.m) *
          Real.exp (-(K.r/32) * diameter I) := by
  obtain ⟨C, hC, hread⟩ := read_derivatives_by_order d hr
  refine ⟨C, hC, ?_⟩
  intro P hm hm₈ I hI F q hq hF C₀ hC₀ hb J M
  let f := fun p : P.Par => fun x => P.qx x p
  have hσ : Adm P 1 := by
    refine ⟨one_pos, le_rfl, fun x i hx => ?_⟩
    rw [hI i] at hx
    cases hx
  obtain ⟨hf, hinner⟩ := hread P 1 hσ
  have hq' : f P.p₀ = fun x => (q x : Amb (d+1)) := (funext hq).symm
  have hF' : ContDiffAt ℝ P.m (normalizedExtension F) (f P.p₀) := hq'.symm ▸ hF
  have he (i : Fin P.m) : fderiv ℝ f P.p₀ (P.dir i) = J i := by
    funext x
    have h := fine_read_first_coarse P (hf.of_le (by simp)) (I i) (P.v i).2 x
    have hdir : P.dir i = (Pi.single (I i) (P.v i).2, 0) := by
      rw [Pt.dir, hI]
    rw [hdir]
    exact h
  have hlabel (i : Fin P.m) : P.lab i = I i := by rw [Pt.lab, hI]; rfl
  rw [fine_spin_comp_eq P F]
  have hloc (j : ℕ) (hj : j ≤ P.m) (s : Fin j → Fin P.m) (y : P.g.X) :
      ‖iteratedFDeriv ℝ j f P.p₀ (P.dir ∘ s) y‖ ≤
        C * Real.exp (-(K.r/8) * ∑ i, (siteDist (P.g.index y) (I (s i)) : ℝ)) := by
    simpa only [f, Function.comp_def, hlabel, one_pow, inv_one, mul_one] using
      hinner j (hj.trans hm₈) s y
  have h := localized_comp_lower_terms P.legal (show 0 < K.r/8 by positivity)
    hC₀ hC hm F q I hq' P.dir (hf.of_le (by simp)) hF' hb hloc
  have ha : K.r / 8 / 4 = K.r / 32 := by ring
  have hM : K.r / 8 / 2 = K.r / 16 := by ring
  rwa [hq', funext he, ha, hM] at h

/-- The pure incoming jet has one highest-order coefficient independent of
the grid side and a lower-order coefficient depending on the side. -/
theorem pure_lift_highest_envelope {K : Consts} (d n : ℕ) (hn : n+2 ≤ 8)
    {csp cprev : ℝ} (hr : 0 < K.r) (hcsp : 0 < csp) (hcprev : 0 < cprev) :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧
    ∀ (G : Geo K d) (z : EuclidCoords G.g.X d) (I : Fin (n+2) → G.g.Y)
      (v : Fin (n+2) → Amb (d+1)) (hv : ∀ i, ‖v i‖ ≤ 1),
      let P : Pt K d := ⟨G, z, n+2, Sum.inr ∘ I, fun i => (0, v i),
        fun i => ⟨by simp, hv i⟩⟩
      (∀ e, chord P.V e ≤ P.τ) →
      P.τ ≤ (P.g.L : ℝ)⁻¹ →
      2*((n+1 : ℕ) : ℝ)*K.a ≤ csp*P.g.L → (n : ℝ)*(K.a/P.g.L) ≤ cprev/2 →
      ∀ (F : Config P.g.X (d+1) → ℝ) (q : Config P.g.X (d+1)),
      (∀ x, (q x : Amb (d+1)) = P.qx x P.p₀) →
      ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart (chart P.τ)) →
      (∀ r q, q ∈ chart P.τ → F (rotConfig r q) = F q) → q ∈ chart P.τ →
      ∀ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ (Z : Fin (n+2) → P.g.X) (u : Fin (n+2) → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ M₀ * Real.exp (-csp * diameter Z)) →
      (∀ (Z : Fin (n+1) → P.g.X) (u : Fin (n+1) → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ M₁ * Real.exp (-cprev * diameter Z)) →
      (∀ k, 1 ≤ k → k < P.m → ∀ (Z : Fin k → P.g.X) (u : Fin k → Amb (d+1)),
        (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ M₂ * Real.exp (-(K.r/8) * diameter (P.g.index ∘ Z))) →
      let H := ((P.g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16))
      |conditionalJet (P.D.spinLift P.V P.E (fun r => F r.1)) P.V P.z P.I P.v| ≤
        (C₀ * M₀ * (P.g.L : ℝ)^(3 - ((n+2 : ℕ) : ℤ)) + C₁ * M₁ * (P.g.L : ℝ)^2 +
          M₂ * ((Fintype.card (OrderedFinpartition P.m) : ℝ)*(1+C₂*H)^P.m)) *
        Real.exp (-(K.r/32) * diameter I) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, htop⟩ :=
    conditional_highest_derivative d n K.a_pos K.B_pos hcsp hcprev
  obtain ⟨C₂, hC₂, hlow⟩ := pure_lift_lower_terms d hr
  refine ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, ?_⟩
  intro G z I v hv P hV hτL hL hL' F q hq hs hrot hqc M₀ M₁ M₂ hM₀ hM₁ hM₂ h₀ h₁ h₂ H
  have hm : 1 ≤ P.m := by change 1 ≤ n+2; omega
  have hI (i : Fin P.m) : P.I i = .inr (I i) := rfl
  have hτ₁ : P.τ ≤ 1 := P.τ_le.trans (by norm_num)
  have hraw := fun x => (P.PV0_norm x).1
  have hqh (x : P.g.X) : (q x : Amb (d+1)) = P.D.q P.V P.E P.z x :=
    (hq x).trans (P.qx_base x)
  have hsm := (CompactQuartic.smooth_at_config hs hqc).of_le
    (show (P.m : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
  have hdiff := hlow P hm hn I hI F q hq hsm M₂ hM₂ h₂
  have htop' : |iteratedFDeriv ℝ P.m (normalizedExtension F) (fun y => (q y : Amb (d+1)))
      (fun i x => jet (fun V' => P.D.q V' (P.D.localFrame P.V P.E V') P.z x)
        P.V ![I i] ![(P.v i).2])| ≤
      (C₀ * M₀ * (P.g.L : ℝ)^(3 - ((n+2 : ℕ) : ℤ)) + C₁ * M₁ * (P.g.L : ℝ)^2) *
        Real.exp (-(K.a/4) * diameter I) := by
    exact htop P.g P.D P.legal hL hL' P.sum_one P.pred P.τ_pos hτ₁ hτL P.V hV
      hraw P.E P.frame P.z q hqh F M₀ M₁ P.τ hM₀ hM₁ hs hrot hqc h₀ h₁ I
      (fun i => (P.v i).2) (fun i => (P.unit i).2)
  have hrate : K.r/32 ≤ K.a/4 := by linarith [K.r_le, K.a_pos]
  have hdecay : Real.exp (-(K.a/4) * diameter I) ≤ Real.exp (-(K.r/32) * diameter I) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _))
  have ht := htop'.trans (mul_le_mul_of_nonneg_left hdecay (by positivity))
  have hh (s t : ℝ) : |s| ≤ |t|+|s-t| := by
    have h := abs_add_le t (s-t)
    rwa [add_comm, sub_add_cancel] at h
  exact ((hh _ _).trans (add_le_add ht hdiff)).trans_eq (by dsimp only [H]; ring)

end SigmaModel.RegularSizeEstimate
