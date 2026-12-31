module

public import KPZ.Proofs.Sec05.Contacts.Scale
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The quotient satisfies the normalized classical equation

The scalar time dilation agrees with the squared scale of the Laplacians.
Dividing by the product of the rescaled profiles leaves precisely the two
first-order terms of the normalized comparison argument.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff Topology

namespace KPZ.Contacts

private theorem diffusion_congr {k : ℕ} (i : ℕ) {x : ContactIndex k → Plane}
    {f g : (ContactIndex k → Plane) → ℝ} (h : f =ᶠ[𝓝 x] g) :
    contactPiDiffusion (contactRates i) f x = contactPiDiffusion (contactRates i) g x := by
  unfold contactPiDiffusion
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (contactRates i j * ·)
  let L : Plane → ContactIndex k → Plane := fun z => Function.update x j z
  have hc : Continuous L := (contact_update_smooth x j).continuous
  have ht : Tendsto L (𝓝 (x j)) (𝓝 x) := by
    have hh : Tendsto L (𝓝 (x j)) (𝓝 (L (x j))) := hc.continuousAt
    simpa only [L, Function.update_eq_self] using hh
  have he : (fun y => f (L y)) =ᶠ[𝓝 (x j)] fun y => g (L y) := h.comp_tendsto ht
  exact (laplacian_congr_nhds he).eq_of_nhds

private theorem scaled_time_deriv (ρ t : ℝ) :
    HasDerivAt (contactScaleTime ρ) (ρ ^ 2) t := by
  unfold contactScaleTime
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const (3 / 4)).const_mul (ρ ^ 2)

public theorem contact_scaled_solution {k : ℕ} (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (y₀ : Fin k → Plane) {η : Mollifier} {d v : ℝ} {χ : Plane → ℝ} (hχ : IsDiskProfile η d v χ)
    (hpos : ∀ z : Plane, ‖z‖ < 1 → 1 ≤ χ z ∧ ‖z‖ * ‖gradient χ z‖ ≤ χ z / 4)
    {G : ℝ × Position k → ℝ} (hG : ContinuousOn G (contactCylinder ρ y₀))
    (hsp : ∀ t ∈ Ioo (-ρ ^ 2) 0, ContDiffOn ℝ 2 (fun p => G (t, p)) (contactBalls ρ y₀))
    (ht : ∀ t ∈ Ioo (-ρ ^ 2) 0, ∀ p ∈ contactBalls ρ y₀,
      HasDerivAt (fun t' => G (t', p)) (contactOperator η d v i G t p) t) :
    let h := contactScaledProfile ρ χ
    let U := fun p : ℝ × (ContactIndex k → Plane) => G (contactScale ρ y₀ p) / contactPiWeight h p.2
    ContinuousOn U (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) ∧
      ContactPiSolution (contactRates i) (contactField h)
        (Ioo 0 (3 / 4)) (contactPiOpen (3 / 4)) U := by
  let h := contactScaledProfile ρ χ
  let H := contactPiWeight (k := k) h
  let S := contactPiOpen (J := ContactIndex k) (3 / 4)
  let Q := Icc (0 : ℝ) (3 / 4) ×ˢ contactPiClosed (J := ContactIndex k) (3 / 4)
  let G' := G ∘ contactScale ρ y₀
  let U := fun p : ℝ × (ContactIndex k → Plane) => G' p / H p.2
  have hχ₂ := (contDiff_infty.mp hχ.contDiff) 2
  have hh : ContDiff ℝ 2 h := contactScaledProfile_smooth ρ hχ₂
  have hp (x : ContactIndex k → Plane) (hx : x ∈ contactPiClosed (3 / 4)) (j : ContactIndex k) :
      0 < h (x j) := zero_lt_one.trans_le
    (contactScaledProfile_bounds hρ hr hχ₂ hpos (x j)
      ((contactPiClosed_mem.mp hx j).trans_lt (by norm_num))).1
  have hH : ContDiff ℝ 2 H := by unfold H contactPiWeight; fun_prop
  have hpH (x : ContactIndex k → Plane) (hx : x ∈ contactPiClosed (3 / 4)) : 0 < H x :=
    mul_pos (hp x hx none) (hp x hx (some none))
  have hGc : ContinuousOn G' Q := hG.comp (contactScale_continuous ρ y₀).continuousOn
    (contactScale_maps_closed hρ y₀)
  refine ⟨hGc.div (hH.continuous.comp continuous_snd).continuousOn (fun p hp => (hpH p.2 hp.2).ne'), ?_⟩
  have hspace (t : ℝ) (hte : t ∈ Ioo (0 : ℝ) (3 / 4)) (x : ContactIndex k → Plane) (hx : x ∈ S) :
      ContDiffAt ℝ 2 (fun y => G' (t, y)) x := by
    have hc := (hsp _ (contactScale_interior_time hρ hte)).contDiffAt
      ((contact_balls_open ρ y₀).mem_nhds (contactScale_interior_space hρ y₀ hx))
    exact hc.comp x (contactScaleSpace_smooth ρ y₀).contDiffAt
  have hu (t : ℝ) (hte : t ∈ Ioo (0 : ℝ) (3 / 4)) (x : ContactIndex k → Plane) (hx : x ∈ S) :
      ContDiffAt ℝ 2 (fun y => U (t, y)) x :=
    (hspace t hte x hx).div hH.contDiffAt (hpH x (contactPiOpen_subset_closed hx)).ne'
  constructor
  · intro t hte x hx
    exact (hu t hte x hx).contDiffWithinAt
  · intro t hte x hx
    let T := contactScaleTime ρ t
    let X := contactScaleSpace ρ y₀ x
    let w := contactScaledPotential η d v ρ
    let F := fun y => U (t, y)
    have hX := contactScale_interior_space hρ y₀ hx
    have hT := contactScale_interior_time hρ hte
    have hsp' : ContDiffAt ℝ 2 (fun p => G (T, p)) X :=
      (hsp T hT).contDiffAt ((contact_balls_open ρ y₀).mem_nhds hX)
    have hGder := (ht T hT X hX).comp t (scaled_time_deriv ρ t)
    have hf (j : ContactIndex k) := hp x (contactPiOpen_subset_closed hx) j
    have he (j : ContactIndex k) : Δ h (x j) + w (x j) * h (x j) = 0 :=
      contactScaledProfile_eq hρ hr hχ _ ((contactPiOpen_mem.mp hx j).trans (by norm_num : (3 / 4 : ℝ) < 1))
    have hEq : (fun y => H y * F y) =ᶠ[𝓝 x] fun y => G' (t, y) := by
      filter_upwards [(contactPiOpen_isOpen (J := ContactIndex k) (3 / 4)).mem_nhds hx] with y hy
      change H y * (G' (t, y) / H y) = G' (t, y)
      field_simp [(hpH y (contactPiOpen_subset_closed hy)).ne']
    have hMul := contactPi_conjugation i hh (hu t hte x hx) (hf none).ne' (hf (some none)).ne'
      w (he none) (he (some none))
    change contactPiDiffusion (contactRates i) (fun y => H y * F y) x + _ =
      H x * (contactPiDiffusion (contactRates i) F x + contactPiDrift (contactField h x) F x) at hMul
    rw [diffusion_congr i hEq, hEq.eq_of_nhds] at hMul
    have hDiff : contactPiDiffusion (contactRates i) (fun y => G' (t, y)) x =
        ρ ^ 2 * contactDiffusion i (fun p => G (T, p)) X := by
      change contactPiDiffusion (contactRates i) (fun y => G (T, contactScaleSpace ρ y₀ y)) x = _
      exact contactScale_diffusion i ρ y₀ (x := x) (f := fun p => G (T, p)) hsp'
    have hD : contactOperator η d v i G T X * ρ ^ 2 =
        H x * (contactPiDiffusion (contactRates i) F x + contactPiDrift (contactField h x) F x) := by
      rw [← hMul, hDiff]
      change (contactDiffusion i (fun p => G (T, p)) X +
        (pairPotential η d v X.2.1 + pairPotential η d v X.2.2) * G (T, X)) * ρ ^ 2 =
        ρ ^ 2 * contactDiffusion i (fun p => G (T, p)) X + (w (x none) + w (x (some none))) * G (T, X)
      dsimp only [w, contactScaledPotential, X, contactScaleSpace]
      ring
    rw [hD] at hGder
    have hQ := hGder.div_const (H x)
    rw [mul_div_cancel_left₀ _ (hpH x (contactPiOpen_subset_closed hx)).ne'] at hQ
    exact hQ

end KPZ.Contacts
