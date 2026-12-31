module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# ConditionalInverse: the two minimization coordinates
P2:L997–1013, P2:L2536 and P2:L2540.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff

noncomputable section

/-- An arbitrary orthonormal frame exhausts the tangent space. -/
theorem frame_surjective_tangent {X : Type} {d : ℕ} {T : Config X (d+1)}
    {E : Frame d X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (x : X) (u : Bg.SpinTangent (T x)) :
    ∃ v : Amb d, E x v = (u : Amb (d+1)) := by
  obtain ⟨_, ⟨e, he⟩, horth⟩ := hE x
  let f := e.toLinearMap.codRestrict (Bg.SpinTangent (T x)) (fun v => by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ (T x : Amb (d+1)) (e v) = 0
    rw [← he]
    exact horth v)
  have hdim : Module.finrank ℝ (Amb d) = Module.finrank ℝ (Bg.SpinTangent (T x)) := by
    rw [finrank_euclideanSpace_fin]
    have h := Bg.HarmonicsZonal.tangent_finrank (T x)
    omega
  have hf : Function.Injective f := fun a b h => e.injective (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf u
  exact ⟨v, he ▸ congrArg Subtype.val hv⟩

private theorem centre_components {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) (v : Amb d) (s : Amb (d+1)) :
    let c : Amb d := WithLp.toLp 2 (fun k =>
      inner ℝ (E x (WithLp.toLp 2 (Pi.single k 1))) s)
    ‖c - v‖ ≤ ‖s - spinAt (D.pred V x) (E x) v‖ := by
  obtain ⟨_, ⟨e, he⟩, horth⟩ := hE x
  let A := e.toContinuousLinearMap
  let δ := s - spinAt (D.pred V x) (E x) v
  have hA : ∀ u : Amb d, ‖A u‖ = ‖u‖ := e.norm_map
  let c : Amb d := WithLp.toLp 2 (fun k =>
    inner ℝ (E x (WithLp.toLp 2 (Pi.single k 1))) s)
  have hcoord (k : Fin d) :
      (c - v) k = inner ℝ (A (WithLp.toLp 2 (Pi.single k 1))) δ := by
    change c k - v k = _
    have htv (u : Amb d) : inner ℝ (A u) (D.pred V x) = 0 :=
      (real_inner_comm _ _).trans (he ▸ horth u)
    have hinner (u : Amb d) : inner ℝ (A u) (E x v) = inner ℝ u v := by
      rw [he]
      exact e.inner_map_map u v
    have hsingle :
        inner ℝ (WithLp.toLp 2 (Pi.single k 1) : Amb d) v = v k := by
      simp [PiLp.inner_apply, RCLike.inner_apply]
    dsimp only [δ, spinAt]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, htv, hinner, hsingle]
    rw [mul_zero, zero_add]
    have hc : inner ℝ (A (WithLp.toLp 2 (Pi.single k 1))) s = c k := by
      simp only [c, he, A, LinearIsometry.coe_toContinuousLinearMap]
    rw [hc]
  have hId : inner ℝ (A (c - v)) δ = ‖c - v‖ ^ 2 := by
    let B := EuclideanSpace.basisFun (Fin d) ℝ
    have hB (k : Fin d) : B k = WithLp.toLp 2 (Pi.single k 1) := by
      simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hrepr (k : Fin d) : (B.repr (c - v)) k = (c - v) k := by
      rw [OrthonormalBasis.repr_apply_apply, hB]
      simp [PiLp.inner_apply, RCLike.inner_apply]
    calc
      _ = inner ℝ (A (∑ k, (B.repr (c-v)) k • B k)) δ := by rw [B.sum_repr]
      _ = ∑ k, (c-v) k ^ 2 := by
        rw [map_sum, sum_inner]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, real_inner_smul_left, hrepr, hB, ← hcoord, sq]
      _ = _ := (EuclideanSpace.real_norm_sq_eq (c-v)).symm
  have hbound := real_inner_le_norm (A (c-v)) δ
  rw [hId, hA] at hbound
  change ‖c-v‖ ≤ ‖δ‖
  by_cases hv : ‖c-v‖ = 0
  · exact hv ▸ norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hbound)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

private theorem potential_on_ball {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (T : Config g.X (d+1))
    (hT : ∀ x, (T x : Amb (d+1)) = D.pred V x) (hτ : 0 < D.tests.τ)
    (z : EuclidCoords g.X d) (t : TangentCoords T)
    (ht : ∀ x, E x (euclidSite z x) = (t x : Amb (d+1)))
    (hnorm : ∀ x, ‖euclidSite z x‖ = ‖t x‖)
    (hz : ∀ x, ‖t x‖ ≤ D.tests.τ / 32) :
    D.W V E z = g.W D.φ D.b D.incoming.U V t := by
  have hcut (x : g.X) :
      cutCoord D.trunc D.tests.τ (euclidSite z x) = euclidSite z x := by
    rw [cutCoord, D.trunc.one, one_smul]
    apply (div_le_iff₀ hτ).2
    rw [hnorm]
    linarith [hz x]
  have hq : D.q V E z = movingChart t := by
    funext x
    rw [ConditionalData.q, hcut, movingChart, Bg.spinGraphChart, spinAt, ← hT, ht, hnorm]
  unfold ConditionalData.W Grid.W
  simp only [hcut, hq, hnorm, add_sub_cancel_right]

/-- The supplied moving-ball minimizer is the global minimum in the truncated coordinates. -/
theorem centre_near_minimum {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {zstar : EuclidCoords g.X d}
    {Sstar : Config g.Y (d+1) → Config g.X (d+1)}
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ)
    (huniq : ∀ z, D.W V E z ≤ D.W V E zstar → z = zstar)
    (hzstar : ∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ/32)
    (hS : g.IsMinimum D.φ D.b D.tests.τ D.incoming.K D.incoming.U V (Sstar V))
    (hclose : ∀ x, ‖(D.centres V x : Amb (d+1)) - (Sstar V x : Amb (d+1))‖ ≤
      Real.sqrt (D.tests.kpen * D.tests.δ) / 8)
    (x : g.X) :
    ‖euclidSite zstar x - D.centreCoord V E x‖ ≤
      Real.sqrt (D.tests.kpen * D.tests.δ) / 8 := by
  obtain ⟨T, hT, t, ht, hspin, hminT⟩ := hS
  have hET : Stiff.IsFrame (fun y => (T y : Amb (d+1))) E := by
    rw [show (fun y => (T y : Amb (d+1))) = D.pred V from funext hT]
    exact hE
  choose v hv using fun y => frame_surjective_tangent hET y (t y)
  choose e he using fun y => (hE y).2.1
  let z : EuclidCoords g.X d := fun c => v c.1 c.2
  have hsite (y : g.X) : euclidSite z y = v y :=
    WithLp.toLp_ofLp 2 (v y)
  have hz (y : g.X) : ‖euclidSite z y‖ = ‖t y‖ := by
    rw [hsite, ← (e y).norm_map, ← he, hv]
    rfl
  have hW := potential_on_ball D V E T hT hτ z t (fun y => (congrArg (E y) (hsite y)).trans (hv y))
    hz ht
  let tstar : TangentCoords T := fun y => ⟨E y (euclidSite zstar y), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [hT]
    exact (hE y).2.2 _⟩
  have htstar (y : g.X) : ‖euclidSite zstar y‖ = ‖tstar y‖ := by
    change ‖euclidSite zstar y‖ = ‖E y (euclidSite zstar y)‖
    rw [he]
    exact ((e y).norm_map _).symm
  have hWstar := potential_on_ball D V E T hT hτ zstar tstar (fun _ => rfl)
    htstar (fun y => htstar y ▸ hzstar y)
  have hzz : z = zstar := by
    apply huniq
    rw [hW, hWstar]
    exact hminT tstar (fun y => htstar y ▸ hzstar y)
  have hspin' : (Sstar V x : Amb (d+1)) =
      spinAt (D.pred V x) (E x) (euclidSite zstar x) := by
    rw [← hzz, hspin, movingChart, Bg.spinGraphChart, spinAt, hT, hsite, hv]
    rw [← hsite, hz]
    rfl
  rw [norm_sub_rev]
  exact (centre_components hE x (euclidSite zstar x) (D.centres V x : Amb (d+1))).trans
    (by simpa only [← hspin'] using hclose x)

end

end SigmaModel.ConditionalInverse

