module

public import SigmaModel.Proofs.Step.Nominal.FormalBudget
public import SigmaModel.Proofs.Step.Nominal.PolyAssembly
public import SigmaModel.Proofs.Step.Nominal.Scales

/-! NominalTerms: polynomial bounds, energy and polynomial tails, and strength
differences (L2082–L2095, L2130–L2134). -/

public section

namespace SigmaModel

open Nominal

private structure NominalData (n : ℕ) (Cl : StepClass) (X : StepData) (K : ℝ) : Prop where
  coef : CoefBound (X.formalOut n).poly (fun _ _ => K⁻¹) K
  c₀ : X.S.c₀ = Cl.c₀
  rows : ∀ (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)),
    ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1-f.1)) *
      |X.S.edge (X.lvl+1) (toPlane (f.1-e.1)) e.2 f.2| ≤ Cl.B
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes

private theorem nominal_inputs (n : ℕ) (Cl : StepClass) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => NominalData n Cl X K := by
  obtain ⟨m,L₀,P₀,h⟩ := Nominal.formal_budget n Cl hCl
  refine ⟨m,L₀,P₀,fun L hL σ a => ?_⟩
  obtain ⟨W₀,hW₀,h⟩ := h L hL σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  refine ⟨K,hK,fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  refine ⟨H₀,fun H hH k hk X hX => ?_⟩
  have ha := (h H hH k hk X hX).1
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  refine ⟨ha, by rw [hS]; rfl, ?_, hX.sym⟩
  intro e S
  have hr := hO.bounded.root'.1 e
  rw [hO.step.2.2.2.2] at hr
  have h := (hr.1.sum_le_tsum S (fun f _ => by positivity)).trans hr.2
  simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane,
    Real.norm_eq_abs] using h

private theorem energy_tail_scaled {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : StepData}
    {R : Restoration 𝕜 n} {c C s K : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hX : X.IsLarge 4 K) (hK : 1 ≤ K) (hKc : 512/c ≤ K)
    (hu : R.u = X.u') (hM : R.M = X.M') (hu₁ : R.u ≤ 1)
    (hl : (energyType R).IsLocal Periods.plane 8 R.u)
    (hb : ((energyType R).away Periods.plane R.M).NormLe Periods.plane 8 R.M R.u s
      (C*R.u^2*Real.exp (-c*R.M/256)))
    (B : 𝕜) (hB : ‖B-(X.b:𝕜)‖ ≤ X.b/4) :
    (scaleFamily (B-(X.b:𝕜)) (R.energyRaw.away Periods.plane R.M)).IsLocal
        Periods.plane 8 R.u ∧
      (scaleFamily (B-(X.b:𝕜)) (R.energyRaw.away Periods.plane R.M)).NormLe
        Periods.plane 8 R.M R.u s (C*X.eps^6) := by
  have h := scale_tested (B-(X.b:𝕜)) (cast_tested hl.away hb)
  rw [← cast_away, ← energyRaw_eq] at h
  refine ⟨h.1,h.2.mono ?_⟩
  have hb₀ := zero_lt_one.trans_le hX.normal.strength
  have hKc' : 2/(c/256) ≤ K := by convert hKc using 1; ring
  have ht := large_tail hK hX (show 0 < c/256 by positivity) hKc'
  have hu₀ : 0 ≤ R.u := by rw [hu]; exact hX.ratioU.1.le.trans hX.ratioU.2.1
  calc
    _ ≤ X.b*(C*1*X.b⁻¹^4) := by
      gcongr
      · linarith
      · exact pow_le_one₀ hu₀ hu₁
      · rw [hM]
        convert ht using 1; ring
    _ = _ := by
      rw [show X.eps^6 = (X.eps^2)^3 by ring, eps_sq_eq_inv X hb₀]
      field_simp [hb₀.ne']

theorem NominalTerms.proof_of (hLarge : LargeStep.Stmt) : NominalTerms.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨CE,hCE,hE⟩ := energy_type_bounds n s Cl.c Cl.B Cl.c₀ hs hCl.c_pos hCl.B_pos.le
  have hP (K : ℝ) := poly_type_bounds n s (max 1 K)⁻¹ hs
    (inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 K)))
  choose CP hCP hP using hP
  let J (K : ℝ) := nominalThreshold s Cl.c (CP K) K
  let F (K : ℝ) := 1+5*12288*CP K*K+10*CP K*K+CE
  refine Uniformly.step hLarge hn (nominal_inputs n Cl hCl)
    (fun _ => 4) (fun _ => 6) (fun _ K => J K) (fun _ K => F K) ?_ ?_
  · intro _ K hK
    dsimp [F]
    have h := hCP K
    linarith [mul_nonneg (by positivity : 0 ≤ 5*12288*CP K) (zero_le_one.trans hK),
      mul_nonneg (by positivity : 0 ≤ 10*CP K) (zero_le_one.trans hK)]
  · intro m K X hK hX hInput 𝕜 _ e v hf B hB
    let R := X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) hf
    have hu : R.u = X.u' := rfl
    have hM : R.M = X.M' := rfl
    have hb : R.b = X.b := rfl
    have hCPK := hCP K
    obtain ⟨ha,hc₀,hrows,hsym⟩ := hInput
    have hscale := nominal_scales X hs hCl.c_pos hCPK hK
      (le_max_right 1 (J K)) hX
    have hK' : 1 ≤ max 1 (J K) := le_max_left _ _
    have hA : 0 ≤ K := zero_le_one.trans hK
    have hC : 0 ≤ CP K*K := mul_nonneg (zero_le_one.trans hCPK) hA
    have hpoly p hp := hP K 𝕜 R K X.u' X.M' hA hscale.u_pos hscale.u_le
      hscale.M_pos (by simpa [max_eq_right hK] using hscale.poly_load)
      hsym (by
        change CoefBound (X.formalOut n).poly (fun _ _ => (max 1 K)⁻¹) K
        simpa only [max_eq_right hK] using ha) p hp
    have hp : PolyTested R s (CP K*K) K⁻¹ := by
      constructor
      · exact fun p hp => (hpoly p hp).1
      · intro p hp
        simpa only [hu, hM] using (hpoly p hp).2.1
      · intro p hp
        simpa only [hu, hM, max_eq_right hK] using (hpoly p hp).2.2
    have henergy := hE 𝕜 R X.u' X.M' hscale.u_pos hscale.u_le hscale.M_pos
      hscale.energy_load hc₀ hrows
    obtain ⟨hl,hN⟩ := poly_at_strength R hC hp hX hu B hB
    refine ⟨hl,hN.mono ?_, ?_, ?_⟩
    · dsimp [F]
      gcongr
      linarith [mul_nonneg (by positivity : 0 ≤ 10*CP K) hA]
    · intro d
      have hpaway := poly_away_at_strength R hC hp hX hK' hu hM
        (by simpa only [hu] using hscale.u_le) (inv_pos.mpr (zero_lt_one.trans_le hK))
        hscale.poly_tail B hB
      have heaway := energy_tail_scaled (R := R) (zero_le_one.trans hCE) hCl.c_pos
        hX hK' hscale.energy_tail hu hM (by simpa only [hu] using hscale.u_le)
        henergy.1 henergy.2.2 B hB
      change ((R.nominal d (B-(X.b:𝕜))).away Periods.plane R.M).NormLe
        Periods.plane 8 R.M R.u s (F K*X.eps^6*X.big^6)
      rw [nominal_away_eq R d (B-(X.b:𝕜)), hb,
        show (X.b : 𝕜) + (B-(X.b:𝕜)) = B by ring]
      have hsum := TermFamily.addTestedBounds heaway hpaway
      apply hsum.2.mono
      calc
        _ = (CE+10*CP K*K)*X.eps^6 := by ring
        _ ≤ F K*X.eps^6 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [F]
          linarith [mul_nonneg (by positivity : 0 ≤ 5*12288*CP K) hA]
        _ ≤ F K*X.eps^6*X.big^6 :=
          le_mul_of_one_le_right (by dsimp [F]; positivity) (one_le_pow₀ hX.normal.big)
    · intro B' hB'
      exact poly_strength_difference R hC hp hX hu
        (by simpa only [hu] using hscale.u_le)
        (by simpa only [hu] using hscale.lipschitz) B B' hB hB'

end SigmaModel


