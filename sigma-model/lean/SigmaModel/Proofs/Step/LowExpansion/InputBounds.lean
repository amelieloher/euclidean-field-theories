module

public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs

/-! Choose one constant for the finite stencils, old families and formal displacement error
(L2036–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FormalContraction FormalBoundsEstimates ObsFold

/-- Numerical and coefficient estimates at a fixed common constant. -/
structure PlaneInputConstants (p : BoundParams) (Km K : ℝ) : Prop where
  margin : Km ≤ K
  side : (p.l:ℝ) ≤ K
  mass : 1+p.B+((√p.c₀+p.B)*(4*Real.exp p.c)+p.B)+
    ((√p.c₀+p.B)*(4*Real.exp p.c)+p.B)^2+p.B^2 ≤ K
  bound : p.B ≤ K
  rate : ∀ q ∈ polyOrders, K⁻¹ ≤ p.σ q
  origin : ∀ d : BoundData p, OriginMass d.I K
  coeff : ∀ (X₀ : StepData), X₀.g.IsLawful → X₀.g.side = p.l → X₀.S.c₀ = p.c₀ →
    (false,false,false) ∈ X₀.sym →
    X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane p.c p.B →
    InBox p.σ (fun _ => p.B) X₀.poly → ∀ Y j, j ≤ 7 →
      (PowerSeries.coeff j ((X₀.shortIn p.n).exponentAt Y -
        (cutFormal (X₀.shortIn p.n) (X₀.M/1000)).exponentAt Y)).NormLe
        (fun _ => 1) (K*Real.exp (-K⁻¹*X₀.M))

private theorem short_smallOn (n : ℕ) (X₀ : StepData) {c B : ℝ}
    (hsmall : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane c B) :
    (X₀.shortIn n).ops.SmallOn (X₀.shortIn n).grid
      (X₀.shortIn n).fine (X₀.shortIn n).coarse c B := by
  change (X₀.shortO.fold Periods.plane Periods.plane).SmallOn X₀.g
    Periods.plane Periods.plane c B
  rw [StepOps.fold_plane]
  exact hsmall

private theorem origin_read (p : BoundParams) (Km K : ℝ)
    (C : PlaneInputConstants p Km K) (X₀ : StepData)
    (hg : X₀.g.IsLawful) (hl : X₀.g.side = p.l) (h₀ : X₀.S.c₀ = p.c₀)
    (hs : (false,false,false) ∈ X₀.sym)
    (hsmall : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane p.c p.B)
    (hbox : InBox p.σ (fun _ => p.B) X₀.poly) :
    OriginMass (X₀.shortIn p.n) K ∧
      OriginMass (cutFormal (X₀.shortIn p.n) (X₀.M/1000)) K := by
  let I := X₀.shortIn p.n
  let J := cutFormal I (X₀.M/1000)
  have hI := short_smallOn p.n X₀ hsmall
  have hsym : I.sym.Nonempty := ⟨_,hs⟩
  let hD : BoundData p := ⟨Lattice,Lattice,inferInstance,inferInstance,I,hg,
    hl,plane_coarse X₀.g,rfl,h₀,hsym,hI,hbox⟩
  let hD' : BoundData p := ⟨Lattice,Lattice,inferInstance,inferInstance,J,hg,
    hl,plane_coarse X₀.g,rfl,h₀,hsym,hI,cutPoly_box _ hbox⟩
  exact ⟨C.origin hD,C.origin hD'⟩

private theorem root_bounds (X₀ : StepData) {c B : ℝ} (hc : 0 < c)
    (hsmall : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane c B) :
    AbsBound X₀.cutO.root ∧ AbsBound X₀.cutO.root' :=
  ⟨AbsBound.of_weighted hc.le (fun _ _ => plane_dist_nonneg _ _) hsmall.root,
    AbsBound.of_weighted hc.le (fun _ _ => plane_dist_nonneg _ _) hsmall.root'⟩

theorem plane_inputs_read (p : BoundParams) (Km K : ℝ)
    (hc : 0 < p.c) (hB : 1 ≤ p.B) (hKm : 1 ≤ Km) (hL : 100 ≤ p.l)
    (C : PlaneInputConstants p Km K)
    (X₀ : StepData) (A : ℕ → ℝ) (hg : X₀.g.IsRegular A)
    (hl : X₀.g.side = p.l) (h₀ : X₀.S.c₀ = p.c₀) (hs : (false,false,false) ∈ X₀.sym)
    (havg : X₀.O.avg = X₀.g.avg)
    (hsmall : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane p.c p.B)
    (hbox : InBox p.σ (fun _ => p.B) X₀.poly)
    (hcov : PlaneCovariance p.n X₀) (hmarg : PlaneMarginBudget p.n X₀ Km) :
    PlaneInputs p.n X₀ K := by
  let I := X₀.shortIn p.n
  have hops : I.ops = X₀.shortO := StepOps.fold_plane _
  have hI := short_smallOn p.n X₀ hsmall
  obtain ⟨hO,hO'⟩ := origin_read p Km K C X₀ hg.lawful hl h₀ hs hsmall hbox
  have hOne : I.AvgOne := by
    intro Y
    rw [hops]
    change HasSum (X₀.O.avg Y) 1
    rw [havg]
    exact avg_hasSum hg Y
  have hst := short_stencils X₀ p.n hg.lawful havg
  have hm := short_fieldMass X₀ p.n hg.lawful hOne
  have hmass := stencil_mass_of_smallOn I hc.le (zero_le_one.trans hB) hI
  have hmass' : StencilMass I K := hmass.mono (by simpa only [show I.c₀ = p.c₀ from h₀]
    using C.mass)
  obtain ⟨hroot,hroot'⟩ := root_bounds X₀ hc hsmall
  refine ⟨⟨A,hg⟩,havg,hl.symm ▸ hL,?_,hs,hst,hm,hmass',
    hO,hO',hroot,hroot',hcov,hmarg.mono hKm C.margin,?_,?_⟩
  · rw [hl]
    exact C.side
  · intro q hq
    exact bound_mono (bound_rate_mono (hbox q hq) (C.rate q hq)) C.bound
  · exact C.coeff X₀ hg.lawful hl h₀ hs hsmall hbox

theorem plane_inputs_at (n L : ℕ) (c₀ c B Km : ℝ) (σ : ℕ × ℕ → ℝ)
    (hc : 0 < c) (hB : 1 ≤ B) (hσ : ∀ p, 0 < σ p) (hKm : 1 ≤ Km)
    (hL : 100 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X₀ : StepData) (A : ℕ → ℝ), X₀.g.IsRegular A →
      X₀.g.side = L → X₀.S.c₀ = c₀ → (false,false,false) ∈ X₀.sym →
      X₀.O.avg = X₀.g.avg → X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane c B →
      InBox σ (fun _ => B) X₀.poly → PlaneCovariance n X₀ → PlaneMarginBudget n X₀ Km →
      PlaneInputs n X₀ K := by
  let P : BoundParams := ⟨n,L,c₀,c,B,σ⟩
  obtain ⟨C,hC,horigin⟩ := origin_mass_of_boundData P (fun q => (hσ q).le)
  obtain ⟨F,d,hF,hd,hcut⟩ := cutFormal_coefficient_bound n L c₀ c B σ hc
    (zero_le_one.trans hB) hσ
  let A₀ := (√c₀+B)*(4*Real.exp c)+B
  let R₀ := 1+B+A₀+A₀^2+B^2
  have hne : polyOrders.Nonempty := by decide
  let δ := polyOrders.inf' hne σ
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    exact fun p _ => hσ p
  let K := 1 + Km + L + C + R₀ + B + F + 1000/d + δ⁻¹
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀,A₀]; positivity
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hKmK : Km ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hCK : C ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hRK : R₀ ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hBK : B ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hFK : F ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hLd : (L:ℝ) ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hKd : 1000/d ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hKδ : δ⁻¹ ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) L, show 0 ≤ 1000/d by positivity, inv_nonneg.mpr hδ.le]
  have hKpos := zero_lt_one.trans_le hK
  have hrate : K⁻¹ ≤ δ := by
    have hh := inv_anti₀ (inv_pos.mpr hδ) hKδ
    simpa using hh
  have hrate' : K⁻¹ ≤ d/1000 := by
    have hh : (d/1000)⁻¹ ≤ K := by simpa only [inv_div] using hKd
    simpa using inv_anti₀ (by positivity : 0 < (d/1000)⁻¹) hh
  refine ⟨K,hK,?_⟩
  have hread : PlaneInputConstants P Km K := by
    refine ⟨hKmK,hLd,?_,hBK,?_,fun d => (horigin d).mono hCK,?_⟩
    · exact hRK
    · intro q hq
      exact hrate.trans (Finset.inf'_le _ hq)
    · intro X₀ hg hl h₀ hs hsmall hbox Y j hj
      let I := X₀.shortIn n
      have hh := hcut I rfl h₀ hg hl ⟨_,hs⟩ rfl rfl
        (by simpa [I,StepData.shortIn,formalInput,StepOps.fold_plane] using hsmall) hbox
        (X₀.M/1000) (by positivity) Y j hj
      apply norm_mono hh
      apply mul_le_mul hFK _ (Real.exp_nonneg _) hKpos.le
      apply Real.exp_le_exp.mpr
      have hh' := mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α := ℝ) X₀.M)
      linarith
  exact plane_inputs_read P Km K hc hB hKm hL hread

end SigmaModel.LowExpansionAux


