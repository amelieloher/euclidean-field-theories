module

public import SigmaModel.Proofs.Obs.EdgeMap.FinalMap

/-! EdgeMap, L952–L984, L6699–L6704, L6705–L6740, L6799–L6805. -/

public section

open scoped Matrix

namespace SigmaModel

open ObsEdgeMap

theorem EdgeMap.proof : EdgeMap.Stmt := by
  intro A F c B hc hB
  obtain ⟨r,M,hr,hM,L,hraw⟩ := raw_uniform A F c B hc hB
  obtain ⟨s,hs,L',hLip⟩ := rawChosen_diff A F c B hc hB
  let a := min r s / 2
  let W := Real.exp a*∑' z : Lattice, Real.exp (-a*euclNorm z)
  let U := M*Real.exp (3*(2*a))^3
  let N := 1+4*U*W
  have ha : 0 < a := half_pos (lt_min hr hs)
  have har : 2*a ≤ r := by
    dsimp [a]
    linarith only [min_le_left r s]
  have has : 2*a ≤ s := by
    dsimp [a]
    linarith only [min_le_right r s]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have raw (H : Input A F c B) (hL : L ≤ H.g.side) :
      MapEquations H (rawChosen A F c B H.g H.β H.β') ∧
      MapEstimate H.g (rawChosen A F c B H.g H.β H.β') (2*a) M := by
    obtain ⟨h1,h2,h3⟩ := hraw H hL H.inv H.inv_bound H.inv_eq
    have he : MapEstimate H.g (H.rawMap H.inv) r M := h3
    have hval : ValueEstimate H.g (H.rawMap H.inv) r (M/H.g.side) := by
      intro e f
      simpa only [latticeDiff,List.length_nil,zero_add,pow_one] using h3 [] (by simp) e.1 e.2 f
    have habs := hval.absBound H.grid.lawful hr (by positivity) (H.raw_translate H.inv)
    rw [rawChosen_eq H]
    exact ⟨⟨habs,h1,h2⟩,he.mono har hM.le le_rfl⟩
  refine ⟨finalMap A F c B,a,N,max L L',ha,hN,?_,?_⟩
  · intro g hg hlarge κ C β β' hκ hC hβ hβ'
    let H : Input A F c B := ⟨g,κ,C,β,β',hg,hκ,hC,hβ,hβ'⟩
    have hL : L ≤ g.side := (le_max_left _ _).trans hlarge
    have h1 := raw H hL
    have h2 := raw H.swap hL
    have he := finalMap_equations H hc.le h1.1 h2.1
    have hb := finalMap_estimate H (by positivity : 0 ≤ 2*a) hM.le h1.2 h2.2
    have hcov := finalMap_covariant H
    have hk := hb.kernel H.grid.lawful ha hU hcov
    refine ⟨he.first,he.second,?_,?_,finalMap_turn g β β',finalMap_mirror g β β'⟩
    · intro ds hds i
      refine kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        le_rfl ?_ ?_ (hk ds hds i)
      · change (4*U*W)/(g.side : ℝ)^(1+ds.length) ≤ N/(g.side : ℝ)^(1+ds.length)
        gcongr
        dsimp only [N]
        linarith
      · change (4*U*W)*(g.side : ℝ) ≤ N*g.side
        gcongr
        dsimp only [N]
        linarith
    · exact hcov
  · intro ℓ hℓ
    obtain ⟨D,hD,hDlip⟩ := hLip ℓ ((le_max_right _ _).trans hℓ)
    let V := D*Real.exp (2*(2*a))^3
    let E := (1+(ℓ:ℝ)^2*2)*(2*V*W)
    refine ⟨E,?_⟩
    intro g hg hside κ₁ κ₂ C₁ C₂ β₁ β₁' β₂ β₂' t hκ₁ hκ₂ hC₁ hC₂
      hβ₁ hβ₂ hβ₁' hβ₂' hd hdβ hdβ'
    let H : Input A F c B := ⟨g,κ₁,C₁,β₁,β₁',hg,hκ₁,hC₁,hβ₁,hβ₁'⟩
    let K : Input A F c B := ⟨g,κ₂,C₂,β₂,β₂',hg,hκ₂,hC₂,hβ₂,hβ₂'⟩
    have ht : 0 ≤ t := by simpa using hd ∅
    have h1 := hDlip H K t rfl hside hd hdβ hdβ'
    have h2 := hDlip H.swap K.swap t rfl hside (formDist_swap hd)
      (ObsEdgeLift.dist_swap hdβ) (ObsEdgeLift.dist_swap hdβ')
    have h := finalMap_diff H K rfl (by positivity : 0 ≤ 2*a) (mul_nonneg hD.le ht)
      (h1.mono has (mul_nonneg hD.le ht) le_rfl)
      (h2.mono has (mul_nonneg hD.le ht) le_rfl)
    have hcov : BlockCovariant g (fun e f => finalMap A F c B g β₁ β₁' e f -
        finalMap A F c B g β₂ β₂' e f) := by
      intro e f Z
      have h1 := finalMap_covariant H e f Z
      have h2 := finalMap_covariant K e f Z
      change finalMap A F c B g β₁ β₁' _ _ - finalMap A F c B g β₂ β₂' _ _ = _
      rw [h1,h2]
    have h' : ValueEstimate g
        (fun e f => finalMap A F c B g β₁ β₁' e f-finalMap A F c B g β₂ β₂' e f)
        (2*a) (V*t) := by
      have he : D*t*Real.exp (2*(2*a))^3 = V*t := by dsimp [V]; ring
      rwa [he] at h
    have hk := h'.kernel hg.lawful ha (by dsimp [V]; positivity) hcov
    refine kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      le_rfl ?_ ?_ hk
    · change 2*(V*t)*W ≤ E*t
      dsimp only [E]
      have hh : 0 ≤ (ℓ : ℝ)^2*2*(2*V*W)*t := by dsimp [V]; positivity
      nlinarith only [hh]
    · change (g.side : ℝ)^2*2*(2*(V*t)*W) ≤ E*t
      rw [hside]
      dsimp only [E]
      have hh : 0 ≤ 2*V*W*t := by dsimp [V]; positivity
      nlinarith only [hh]

end SigmaModel
