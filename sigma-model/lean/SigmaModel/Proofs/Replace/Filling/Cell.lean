module

public import SigmaModel.Proofs.Replace.Filling.CellEmbedding
public import SigmaModel.Proofs.Replace.Filling.Normalize
public import SigmaModel.Proofs.Loc.Filling.Square
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! CompactReplaceCellFill (P2:L1389–1393, Paper 1 L2844–2852).
Extend the ambient lattice data by the finite-dimensional McShane theorem.
For small amplitude normalize the extension on the whole square. Otherwise,
normalize its boundary restriction and apply the Lipschitz square filling. -/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.ReplaceFilling

namespace SigmaModel.ReplaceFilling

private abbrev Plane := Fin 2 → ℝ
private abbrev Border := {z : Plane // ‖z‖ = 1}

private noncomputable def K : NNReal := 3 * lipschitzExtensionConstant (Amb 3)

private theorem K_pos : 0 < (K : ℝ) := by
  have h := lipschitzExtensionConstant_pos (Amb 3)
  exact_mod_cast (show 0 < K by unfold K; positivity)

private theorem coord_bound (c : MeshCell) (hc : 0 < c.side) (x y : Site 0 0) :
    |(planeX x : ℝ) - planeX y| + |(planeY x : ℝ) - planeY y| ≤
      c.side * dist (cellEmbed c x) (cellEmbed c y) := by
  have hn : (0 : ℝ) < c.side := by exact_mod_cast hc
  have h₁ := norm_le_pi_norm (cellEmbed c x - cellEmbed c y) 0
  have h₂ := norm_le_pi_norm (cellEmbed c x - cellEmbed c y) 1
  rw [← dist_eq_norm] at h₁ h₂
  simp only [Pi.sub_apply, Real.norm_eq_abs, cellEmbed_sub_coord c hc] at h₁ h₂
  norm_num at h₁ h₂
  rw [abs_div, abs_mul, abs_of_pos hn] at h₁ h₂
  norm_num at h₁ h₂
  have h₁' := (div_le_iff₀ hn).mp h₁
  have h₂' := (div_le_iff₀ hn).mp h₂
  linarith

private theorem exists_ambient_extension (c : MeshCell) (hc : 0 < c.side)
    (q : Config (Site 0 0) 3) {A : ℝ} (hA : 0 ≤ A)
    (hq : ∀ e ∈ insideBonds c.boundary, chord q e ≤ A/c.side) :
    ∃ F : Plane → Amb 3, LipschitzWith (K * ⟨A,hA⟩) F ∧
      ∀ x ∈ c.boundary, F (cellEmbed c x) = q x := by
  classical
  let S : Set Plane := cellEmbed c '' (↑c.boundary : Set (Site 0 0))
  let f (z : Plane) : Amb 3 := q (Function.invFun (cellEmbed c) z)
  have hf : ∀ x, f (cellEmbed c x) = q x := by
    intro x
    simp only [f, Function.leftInverse_invFun (cellEmbed_injective c hc) x]
  let L : NNReal := ⟨3*A, by positivity⟩
  have hLip : LipschitzOnWith L f S := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hf,hf,dist_eq_norm]
    have h := cell_boundary_chord c q (div_nonneg hA (Nat.cast_nonneg _)) hq x y hx hy
    have h' := mul_le_mul_of_nonneg_left (coord_bound c hc x y)
      (show 0 ≤ 3*(A/c.side) by positivity)
    have hn : (c.side : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    refine h.trans (h'.trans_eq ?_)
    change _ = (3*A)*dist (cellEmbed c x) (cellEmbed c y)
    field_simp)
  obtain ⟨F,hF,hEq⟩ := hLip.extend_finite_dimension
  have hKL : lipschitzExtensionConstant (Amb 3) * L = K * ⟨A,hA⟩ := by
    apply Subtype.ext
    change _ * (3*A) = (3 * _) * A
    ring
  refine ⟨F,hKL ▸ hF,fun x hx => ?_⟩
  exact (hEq (show cellEmbed c x ∈ S from ⟨x,hx,rfl⟩)).symm.trans (hf x)

private theorem sampling (c : MeshCell) (hc : 0 < c.side)
    (q : Config (Site 0 0) 3) (g : Plane → Sph 3) (L : NNReal)
    (hg : LipschitzOnWith L g (Metric.closedBall 0 1))
    (hb : ∀ x ∈ c.boundary, g (cellEmbed c x) = q x) :
    ∃ v : Config (Site 0 0) 3, (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
      ∀ e ∈ c.bonds, chord v e ≤ 2*(L : ℝ)/c.side := by
  let v : Config (Site 0 0) 3 := fun x => if x ∈ c.sites then g (cellEmbed c x) else q x
  have hv : ∀ x ∈ c.sites, v x = g (cellEmbed c x) := fun x hx => by simp [v,hx]
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    by_cases hs : x ∈ c.sites
    · have hmem : x ∈ c.boundary := by
        by_contra h; exact hx (Finset.mem_sdiff.mpr ⟨hs,h⟩)
      exact (hv x hs).trans (hb x hmem)
    · simp [v,hs]
  · intro e he
    obtain ⟨hs,ht⟩ := mem_inside_bonds.mp he
    have h₁ : cellEmbed c e.1 ∈ Metric.closedBall (0 : Plane) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using cellEmbed_bounds c hc hs
    have h₂ : cellEmbed c e.tip ∈ Metric.closedBall (0 : Plane) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using cellEmbed_bounds c hc ht
    have h := hg.dist_le_mul (cellEmbed c e.1) h₁ (cellEmbed c e.tip) h₂
    have h' := mul_le_mul_of_nonneg_left (cellEmbed_dist_bond c hc e) L.coe_nonneg
    rw [chord,hv _ hs,hv _ ht]
    rw [Subtype.dist_eq,dist_eq_norm] at h
    exact h.trans (h'.trans_eq (by ring))

private theorem normalization_on {F : Plane → Amb 3} {S : Set Plane} {L : NNReal}
    (hf : LipschitzWith L F) (hS : ∀ z ∈ S, 1/2 ≤ ‖F z‖) (a : Sph 3) :
    ∃ g : Plane → Sph 3, LipschitzOnWith (4*L) g S ∧
      ∀ z ∈ S, (g z : Amb 3) = NormedSpace.normalize (F z) := by
  classical
  have hne : ∀ z ∈ S, F z ≠ 0 := by
    intro z hz hn
    have h := hS z hz
    rw [hn,norm_zero] at h
    norm_num at h
  let g (z : Plane) : Sph 3 := if hz : z ∈ S then
      ⟨NormedSpace.normalize (F z), by simp [NormedSpace.norm_normalize (hne z hz)]⟩ else a
  have hg : ∀ z ∈ S, (g z : Amb 3) = NormedSpace.normalize (F z) := by
    intro z hz
    simp [g,hz]
  refine ⟨g,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_),hg⟩
  rw [Subtype.dist_eq,dist_eq_norm,hg x hx,hg y hy]
  have h := normalize_sub_le (by norm_num : (0:ℝ) < 1/2) (hS x hx) (hS y hy)
  have h' := hf.dist_le_mul x y
  rw [dist_eq_norm] at h'
  push_cast
  linarith

private theorem origin_mem_boundary (c : MeshCell) : c.origin ∈ c.boundary := by
  rw [mem_cell_boundary, mem_cell_sites]
  simp

private theorem small_amplitude_fill (c : MeshCell) (hc : 0 < c.side)
    (q : Config (Site 0 0) 3) {A : ℝ} (hA : 0 ≤ A)
    (hsmall : (K : ℝ)*A ≤ 1/4) (F : Plane → Amb 3)
    (hf : LipschitzWith (K * ⟨A,hA⟩) F)
    (heq : ∀ x ∈ c.boundary, F (cellEmbed c x) = q x) :
    ∃ v : Config (Site 0 0) 3, (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
      ∀ e ∈ c.bonds, chord v e ≤ 8*(K : ℝ)*A/c.side := by
  let a := cellEmbed c c.origin
  have ha : ‖a‖ = 1 := cellEmbed_boundary c hc (origin_mem_boundary c)
  have hs (z : Plane) (hz : z ∈ Metric.closedBall (0 : Plane) 1) : 1/2 ≤ ‖F z‖ := by
    have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hd : dist z a ≤ 2 := by
      rw [dist_eq_norm]
      linarith [norm_sub_le z a]
    have h := hf.dist_le_mul z a
    have h' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (K : ℝ)*A by positivity)
    have hua : ‖F a‖ = 1 := by
      change ‖F (cellEmbed c c.origin)‖ = 1
      rw [heq _ (origin_mem_boundary c)]
      simp
    rw [dist_eq_norm] at h
    change _ ≤ (K : ℝ)*A*dist _ _ at h
    have ht := norm_sub_norm_le (F a) (F z)
    rw [hua,norm_sub_rev] at ht
    linarith
  obtain ⟨g,hg,hEq⟩ := normalization_on hf hs (q c.origin)
  have hb : ∀ x ∈ c.boundary, g (cellEmbed c x) = q x := by
    intro x hx
    apply Subtype.ext
    rw [hEq _ (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (cellEmbed_boundary c hc hx).le),
      heq x hx]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)
  obtain ⟨v,hv,hb'⟩ := sampling c hc q g _ hg hb
  refine ⟨v,hv,fun e he => (hb' e he).trans_eq ?_⟩
  change 2*(4*((K : ℝ)*A))/c.side = _
  ring

private theorem boundary_normalization (c : MeshCell) (hc : 0 < c.side)
    (q : Config (Site 0 0) 3) {A : ℝ} (hA : 0 ≤ A)
    (hsmall : (K : ℝ)*A/c.side ≤ 1/4) (F : Plane → Amb 3)
    (hf : LipschitzWith (K * ⟨A,hA⟩) F)
    (heq : ∀ x ∈ c.boundary, F (cellEmbed c x) = q x) :
    ∃ f : Border → Sph 3, LipschitzWith (4*K*⟨A,hA⟩) f ∧
      ∀ x (hx : x ∈ c.boundary), f ⟨cellEmbed c x,cellEmbed_boundary c hc hx⟩ = q x := by
  let S : Set Plane := {z | ‖z‖ = 1}
  have hs (z : Plane) (hz : z ∈ S) : 1/2 ≤ ‖F z‖ := by
    obtain ⟨x,hx,hd⟩ := cellEmbed_boundary_net c hc z hz
    have h := hf.dist_le_mul z (cellEmbed c x)
    have h' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (K : ℝ)*A by positivity)
    rw [dist_eq_norm,heq x hx] at h
    change _ ≤ (K : ℝ)*A*dist _ _ at h
    have ht := norm_sub_norm_le (q x : Amb 3) (F z)
    rw [norm_sub_rev,show ‖(q x : Amb 3)‖ = 1 by simp] at ht
    have h'' : (K : ℝ)*A*(2/c.side) = 2*((K : ℝ)*A/c.side) := by ring
    rw [h''] at h'
    linarith
  obtain ⟨g,hg,hEq⟩ := normalization_on hf hs (q c.origin)
  let f (z : Border) : Sph 3 := g z
  have hLip : LipschitzWith (4*K*⟨A,hA⟩) f := LipschitzWith.of_dist_le_mul (by
    intro x y
    have h := hg.dist_le_mul (x : Plane) x.property (y : Plane) y.property
    change dist (g x) (g y) ≤ (4 * ((K : ℝ)*A))*dist (x : Plane) y at h
    change dist (g x) (g y) ≤ (4 * (K : ℝ)*A)*dist (x : Plane) y
    simpa only [mul_assoc] using h)
  refine ⟨f,hLip,fun x hx => ?_⟩
  apply Subtype.ext
  change (g (cellEmbed c x) : Amb 3) = _
  rw [hEq _ (cellEmbed_boundary c hc hx), heq x hx]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)

end SigmaModel.ReplaceFilling

namespace SigmaModel

theorem CompactReplaceCellFill.proof : CompactReplaceCellFill.Stmt := by
  obtain ⟨D,hD⟩ := LocSquareFill.proof 3 (by norm_num) (4*K*100)
  let C : ℝ := 8*(K : ℝ) + 8*(K : ℝ)*(D : ℝ) + 1
  refine ⟨C,by have := K_pos; positivity,?_⟩
  intro c hc q A hA hA100 hq
  have hc' : (0 : ℝ) < c.side := by exact_mod_cast (show 0 < c.side by omega)
  obtain ⟨F,hf,heq⟩ := exists_ambient_extension c (by omega) q hA hq
  have hC : 8*(K : ℝ) ≤ C := by
    dsimp [C]
    nlinarith [K_pos, D.coe_nonneg, mul_nonneg K_pos.le D.coe_nonneg]
  have hCD : 8*(K : ℝ)*(D : ℝ) ≤ C := by dsimp [C]; linarith [K_pos]
  by_cases hsmall : (K : ℝ)*A ≤ 1/4
  · obtain ⟨v,hv,hb⟩ := small_amplitude_fill c (by omega) q hA hsmall F hf heq
    exact ⟨v,hv,fun e he => (hb e he).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA) hc'.le)⟩
  by_cases hmesh : (K : ℝ)*A/c.side ≤ 1/4
  · obtain ⟨f,hf',hb⟩ := boundary_normalization c (by omega) q hA hmesh F hf heq
    have hLip : LipschitzWith (4*K*100) f := hf'.weaken (by
      have h : (4 : ℝ)*(K : ℝ)*A ≤ 4*(K : ℝ)*100 :=
        mul_le_mul_of_nonneg_left hA100 (by positivity)
      exact_mod_cast h)
    obtain ⟨g,hg,hg'⟩ := hD f hLip
    obtain ⟨v,hv,hb'⟩ := sampling c (by omega) q g D hg
      (fun x hx => (hg' ⟨cellEmbed c x,cellEmbed_boundary c (by omega) hx⟩).trans (hb x hx))
    refine ⟨v,hv,fun e he => (hb' e he).trans ?_⟩
    apply div_le_div_of_nonneg_right _ hc'.le
    have h₁ : 1/4 ≤ (K : ℝ)*A := le_of_lt (lt_of_not_ge hsmall)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (D.coe_nonneg)
    have h₃ := mul_le_mul_of_nonneg_right hCD hA
    nlinarith
  · refine ⟨q,fun _ _ => rfl,fun e he => ?_⟩
    have h₁ : chord q e ≤ 2 := by
      unfold chord
      calc
        _ ≤ ‖(q e.1 : Amb 3)‖ + ‖(q e.tip : Amb 3)‖ := norm_sub_le _ _
        _ = 2 := by norm_num
    refine h₁.trans ?_
    have h₂ : 1/4 < (K : ℝ)*A/c.side := lt_of_not_ge hmesh
    have h₃ := (lt_div_iff₀ hc').mp h₂
    apply (le_div_iff₀ hc').mpr
    have h₄ := mul_le_mul_of_nonneg_right hC hA
    nlinarith

end SigmaModel
