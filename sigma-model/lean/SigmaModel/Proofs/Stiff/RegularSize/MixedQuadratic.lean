module

public import SigmaModel.Proofs.Stiff.RegularSize.QuadraticModel
import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Stiff.RegularFamily.Quadratic

/-! # The quadratic contribution to a mixed response leaf (P2:L2647–2652) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

/-- One coordinate derivative of a function quadratic in the coordinate
variable is homogeneous of degree one, even after parameter differentiation. -/
theorem quadratic_mixed_jet_smul {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {F : E × Z → ℝ} {u : E} (z : Z) (v : Fin n → E × Z) (j : Fin n)
    (hj : (v j).1 = 0) (hv : ∀ i ≠ j, (v i).2 = 0)
    (hF : ∀ t : ℝ, ∀ x y, F (x,t • y) = t^2 * F (x,y))
    (hs : ∀ y, ContDiffAt ℝ n F (u,y)) (t : ℝ) :
    iteratedFDeriv ℝ n F (u,t • z) v = t * iteratedFDeriv ℝ n F (u,z) v := by
  have hh (s : ℝ) (y : Z) :
      s^2 * iteratedFDeriv ℝ n F (u,y) v =
        s * iteratedFDeriv ℝ n F (u,s • y) v := by
    let L := (ContinuousLinearMap.id ℝ E).prodMap (s • ContinuousLinearMap.id ℝ Z)
    have hL (p : E × Z) : L p = (p.1,s • p.2) := rfl
    have hl : F ∘ L = fun p => s^2 • F p := by
      funext p
      rw [Function.comp_apply, hL, hF, smul_eq_mul]
    have he (i : Fin n) : L (v i) = (if i = j then s else 1) • v i := by
      rw [hL]
      by_cases hi : i = j
      · subst i
        ext <;> simp [hj]
      · ext <;> simp [hi, hv i hi]
    have hp : ∏ i : Fin n, (if i = j then s else 1) = s := by simp
    have h := congrArg (fun A => A v) (DriftWard.iterated_linear_precomp L
      (x := (u,y)) (show ContDiffAt ℝ n F (L (u,y)) by rw [hL]; exact hs _))
    rw [hl, hL, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_const_smul_apply' (hs y)] at h
    simpa only [he, ContinuousMultilinearMap.map_smul_univ, hp, smul_apply, smul_eq_mul] using h
  by_cases ht : t = 0
  · have h := hh 2 0
    simp only [smul_zero] at h
    simp only [ht, zero_smul, zero_mul]
    linarith
  · exact mul_left_cancel₀ ht ((hh t z).symm.trans (by ring))

/-- The uncut quadratic is exactly quadratic in the fine coordinates. -/
theorem family_quad_smul {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (V' : Config g.Y (d+1))
    (z : EuclidCoords g.X d) (t : ℝ)
    (hE : Stiff.IsFrame (D.pred V) E) :
    D.quad (D.localFrame V E V') (euclidSite (t • z)) =
      t^2 * D.quad (D.localFrame V E V') (euclidSite z) := by
  have he (x : g.X) : D.localFrame V E V' x (euclidSite (t • z) x) =
      t • D.localFrame V E V' x (euclidSite z x) := by
    obtain ⟨_, ⟨e, he⟩, _⟩ := hE x
    have hs : euclidSite (t • z) x = t • euclidSite z x := rfl
    rw [hs]
    change transport (D.pred V x) (D.pred V' x) (E x (t • euclidSite z x)) =
      t • transport (D.pred V x) (D.pred V' x) (E x (euclidSite z x))
    rw [he, map_smul]
    unfold transport
    rw [real_inner_smul_right]
    rw [smul_sub, smul_smul]
    congr 2
    ring
  unfold ConditionalData.quad
  simp only [he, real_inner_smul_left, real_inner_smul_right]
  simp_rw [show ∀ a b : ℝ, a * (t * (t * b)) = t^2 * (a * b) by intros; ring]
  simp_rw [← Finset.mul_sum]
  ring

/-- A uniform polynomial envelope and degree-one homogeneity give a bound
that vanishes linearly in the coordinates, with half the envelope's decay. -/
theorem homogeneous_siteWeight_bound {g : Grid} {d : ℕ}
    (Y : g.Y) {r C : ℝ} (hC : 0 ≤ C)
    {f : EuclidCoords g.X d → ℝ} (hf : ∀ t : ℝ, ∀ z, f (t • z) = t*f z)
    (hb : ∀ z, |f z| ≤ C * siteWeight r z Y) :
    ∀ z, |f z| ≤ (2*C) * ∑ x, Real.exp (-(r/2) * siteDist Y (g.index x)) *
      ‖euclidSite z x‖ := by
  intro z
  let w (x : g.X) := Real.exp (-(r/2) * siteDist Y (g.index x)) * ‖euclidSite z x‖
  have hw (x : g.X) : 0 ≤ w x := by dsimp [w]; positivity
  have hsq (x : g.X) : (w x)^2 = Real.exp (-r * siteDist Y (g.index x)) *
      ‖euclidSite z x‖^2 := by
    dsimp only [w]
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  let s := ∑ x, w x
  have hs : 0 ≤ s := Finset.sum_nonneg fun x _ => hw x
  by_cases hs0 : s = 0
  · have hz (x : g.X) : ‖euclidSite z x‖ = 0 := by
      have h := Finset.single_le_sum (f := w) (fun x _ => hw x) (Finset.mem_univ x)
      rw [show ∑ x, w x = 0 from hs0] at h
      have h' : w x = 0 := le_antisymm h (hw x)
      exact ((mul_eq_zero.mp h').resolve_left (Real.exp_ne_zero _))
    have hzero : z = 0 := by
      funext i
      have h := norm_eq_zero.mp (hz i.1)
      exact congrFun (congrArg (WithLp.ofLp (p := 2)) h) i.2
    have hf0 : f 0 = 0 := by simpa using hf 0 0
    rw [hzero, hf0, abs_zero]
    positivity
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hsum : ∑ x, w x ^ 2 ≤ s^2 := by
      calc
        _ ≤ ∑ x, w x * s := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := w) (fun x _ => hw x) (Finset.mem_univ x)) (hw x)
        _ = _ := by rw [← Finset.sum_mul, pow_two]
    have hb' := hb (s⁻¹ • z)
    rw [hf, abs_mul, abs_of_pos (inv_pos.mpr hs')] at hb'
    have hscale : siteWeight r (s⁻¹ • z) Y ≤ 2 := by
      unfold siteWeight
      have he (x : g.X) :
          Real.exp (-r * siteDist Y (g.index x)) * ‖euclidSite (s⁻¹ • z) x‖^2 =
            (s⁻¹)^2 * (w x)^2 := by
        rw [show euclidSite (s⁻¹ • z) x = s⁻¹ • euclidSite z x from rfl,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs), hsq, mul_pow]
        ring
      simp_rw [he]
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg s⁻¹)
      rw [← mul_pow, inv_mul_cancel₀ hs0, one_pow] at h
      linarith
    have h := hb'.trans (mul_le_mul_of_nonneg_left hscale hC)
    change |f z| ≤ 2*C*s
    apply (div_le_iff₀ hs').mp
    simpa only [div_eq_mul_inv, mul_comm] using h

/-- The uncut quadratic, in the ambient variables used by `conditionalJet`. -/
theorem ambient_quad_smooth {g : Grid} {d : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.quad (D.localFrame V E V') (euclidSite p.2)) p.1)
      (fun y => (V y : Amb (d+1)), z) := by
  obtain ⟨S⟩ := RegularFamily.local_chart D hV hpred hE
  let L := (RegularFamily.flatMap g.Y (d+1)).prodMap
    (ContinuousLinearMap.id ℝ (EuclidCoords g.X d))
  let base := ((fun y => (V y : Amb (d+1))), z)
  have hL : L base = (fieldCoord V, z) := rfl
  have hbase : L base ∈ S.U ×ˢ (Set.univ : Set (EuclidCoords g.X d)) := ⟨S.base_mem, trivial⟩
  have hs := ((S.quad_smooth hE).contDiffAt
    ((S.isOpen.prod isOpen_univ).mem_nhds hbase)).comp base L.contDiff.contDiffAt
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
    ((S.isOpen.prod isOpen_univ).mem_nhds hbase)] with p hp
  have hne := RegularFamily.fieldDomain_ne (S.subset_fieldDomain hp.1)
  have he : ∀ y, p.1 y ≠ 0 := hne
  unfold Function.comp Function.uncurry RegularFamily.familyQuad
  rw [normalizedExtension, dite_eq_left he, RegularFamily.read, dite_eq_left hne]
  rfl

/-- A jet of the moving-frame quadratic with exactly one fine label is
homogeneous of degree one in the fine coordinates. -/
theorem conditional_quad_single_fine_smul {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (j : Fin k) (x : g.X) (hj : I j = .inl x)
    (hi : ∀ i ≠ j, ∃ Y, I i = .inr Y) :
    let F := fun V' z => D.quad (D.localFrame V E V') (euclidSite z)
    ∀ (t : ℝ) z, conditionalJet F V (t • z) I v = t * conditionalJet F V z I v := by
  intro F t z
  let G := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => F V' p.2) p.1
  let w (i : Fin k) : (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
    match I i with
    | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
    | .inr Y => (Pi.single Y (v i).2, 0)
  change iteratedFDeriv ℝ k G (fun y => (V y : Amb (d+1)), t • z) w =
    t * iteratedFDeriv ℝ k G (fun y => (V y : Amb (d+1)), z) w
  apply quadratic_mixed_jet_smul z w j
  · simp [w, hj]
  · intro i hi'
    obtain ⟨Y, hY⟩ := hi i hi'
    simp [w, hY]
  · intro s u y
    dsimp only [G]
    unfold normalizedExtension
    by_cases h : ∀ Y, u Y ≠ 0
    · rw [dite_eq_left h, dite_eq_left h]
      exact family_quad_smul D V E _ _ _ hE
    · rw [dite_eq_right h, dite_eq_right h, mul_zero]
  · exact fun y => (ambient_quad_smooth D hV hpred hE y).of_le (by simp)

end SigmaModel.RegularSizeEstimate
