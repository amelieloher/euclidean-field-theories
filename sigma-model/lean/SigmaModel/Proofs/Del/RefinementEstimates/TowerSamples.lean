module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshSequence
public import SigmaModel.Proofs.Del.RefinementEstimates.WindowValues
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: actual affine samples from the tracked tower
P2:L4461–4474. The same depth index determines the lattice, centre, and mesh spacing.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del Stiff

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- View a spin tower as a sequence of affine samples in refinement order. -/
@[expose] noncomputable def chainSamples (hs : (r.schedule H β R).Valid)
    (i : Fin ((r.schedule H β R).J+1)) (o : SiteTower (r.schedule H β R))
    (u : SpinTower (r.schedule H β R)) : MeshSequence where
  side j := (r.schedule H β R).sideAt false (depthLevel i j)
  side_pos j := (r.schedule H β R).levelNeZero hs false (depthLevel i j)
  origin j := o (depthLevel i j)
  spin j := u (depthLevel i j)

private theorem cell_radius_bound {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) :
    ((Nat.ceil (d/h+1)+1 : ℕ) : ℝ)*h ≤ d+3*h := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ d/h+1 by positivity)
  have H := mul_lt_mul_of_pos_right h hh
  rw [add_mul, add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at H
  push_cast
  linarith only [H]

/-- Nodal prediction estimates along the tracked steps control the affine value increments. -/
theorem chain_sample_values {b₁ k s m : ℕ} {η C₀ C_radius t₀ window rad B : ℝ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (i : Fin ((r.schedule H β R).J+1))
    (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R))
    (hp : RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v)
    (hrad : 0 ≤ rad) (hs₀ : 1000*(rad+10) ≤ (s : ℝ))
    (hsize : ∀ j ≤ k,
      4*(L^k*(s+k*(2*m+2)))+1 ≤ (r.schedule H β R).sideAt false (depthLevel i j))
    (hbig : ∀ j ≤ k, 1000*(rad+10)/meshSpacing L j <
      (r.schedule H β R).sideAt false (depthLevel i j))
    {j : ℕ} (hj : j < k)
    (hch : ∀ e : Bond ((r.schedule H β R).sideAt false (depthLevel i j)),
      e.1 ∈ ball (o (depthLevel i j)) (windowRadius L k s m j) →
        chord (u (depthLevel i j)) e ≤ r.τzero*meshSpacing L j^(9/10 : ℝ))
    (hn : let l := depthStep i j (by have := hp.1; omega)
      ∀ x ∈ ball (o l.castSucc) (windowRadius L k s m (j+1)),
        ‖(u l.castSucc x : Amb (r.schedule H β R).n)-
          u l.succ (((r.schedule H β R).grid hs false l).index x)‖ ≤
          B*meshSpacing L j^(9/10 : ℝ)) :
    ∀ z ∈ joinContDisk (rad+5),
      ‖(chainSamples hs i o u).field L (j+1) z-(chainSamples hs i o u).field L j z‖ ≤
        (4*B+48*r.τzero)*meshSpacing L j^(9/10 : ℝ) := by
  have hk := hp.1
  have hL : 1 ≤ L := by have := hr.2.1; omega
  have hL₀ : 0 < L := by omega
  let l := depthStep i j (by omega)
  let g := (r.schedule H β R).grid hs false l
  let h := meshSpacing L (j+1)
  let δ := meshSpacing L j
  have hG : g.Legal := (hD.2.2.1 false l).1
  have hc : l.succ = depthLevel i j := Fin.ext (by dsimp [l]; omega)
  have hco : l.val < i.val := by dsimp [l]; omega
  have hfc := (hp.2.2.2 l (by dsimp [l]; omega) hco).1
  have hδ : h*g.L = δ := by
    change meshSpacing L (j+1)*L = meshSpacing L j
    rw [meshSpacing_succ]
    exact div_mul_cancel₀ _ (by positivity)
  have hH : 4*windowRadius L k s m j+1 ≤ g.coarse := by
    change _ ≤ (r.schedule H β R).sideAt false l.succ
    rw [hc]
    exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (radius_le_max hL k s m j (by omega))) _).trans (hsize j hj.le)
  have hrad' : windowRadius L k s m (j+1) ≤ g.L*windowRadius L k s m j :=
    ((show windowRadius L k s m (j+1) ≤ windowRadius L k s m (j+1)+m+1 by omega).trans
      (radius_buffer hL k s m j hj).2).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hrooms : rad+5+3*δ ≤ (s : ℝ) := by
    linarith only [meshSpacing_le_one hL j, hs₀, hrad]
  have hroomf : rad+5+3*h ≤ (s : ℝ) := by
    linarith only [meshSpacing_le_one hL (j+1), hs₀, hrad]
  have h₁ := interior_radius (k := k) (m := m) hL₀
    ((cell_radius_bound (meshSpacing_pos hL₀ (j+1)) (by linarith : 0 ≤ rad+5)).trans hroomf)
  have h₀ := interior_radius (k := k) (m := m) hL₀
    ((cell_radius_bound (meshSpacing_pos hL₀ j) (by linarith : 0 ≤ rad+5)).trans hrooms)
  have hbig' : (rad+5)/h+2 ≤ g.L*g.coarse := by
    have hh := meshSpacing_pos hL₀ (j+1)
    have hbd := mul_lt_mul_of_pos_right (hbig j hj.le) (meshSpacing_pos hL₀ j)
    rw [div_mul_cancel₀ _ (meshSpacing_pos hL₀ j).ne'] at hbd
    have hbd' : 1000*(rad+10) < (g.coarse : ℝ)*δ := by
      change _ < ((r.schedule H β R).sideAt false l.succ : ℝ)*δ
      rw [hc]
      exact hbd
    change 0 < h at hh
    rw [show (rad+5)/h+2 = (rad+5+2*h)/h by field_simp, div_le_iff₀ hh]
    have he : ((g.L : ℝ)*g.coarse)*h = (g.coarse : ℝ)*δ := by
      rw [mul_comm (g.L : ℝ) (g.coarse : ℝ), mul_assoc, mul_comm (g.L : ℝ) h, hδ]
    rw [he]
    linarith only [hbd', meshSpacing_le_one hL (j+1), hrad]
  have hch' : ∀ e : Bond g.coarse, e.1 ∈ ball (o l.succ) (windowRadius L k s m j) →
      chord (u l.succ) e ≤ r.τzero*δ^(9/10 : ℝ) := by
    let F := fun t : Fin ((r.schedule H β R).J+1) =>
      ∀ e : Bond ((r.schedule H β R).sideAt false t),
        e.1 ∈ ball (o t) (windowRadius L k s m j) → chord (u t) e ≤ r.τzero*δ^(9/10 : ℝ)
    exact (congrArg F hc).mpr hch
  have hτ : 0 < r.τzero := by unfold Rules.Valid at hr; tauto
  have hv := window_value_increment hG (o l.succ) (h := h) (meshSpacing_pos hL₀ (j+1))
    (d := r.τzero*δ^(9/10 : ℝ)) (E := B*δ^(9/10 : ℝ))
    (mul_nonneg hτ.le (Real.rpow_nonneg (meshSpacing_pos hL₀ j).le _))
    (u l.castSucc) (u l.succ) hH hrad' h₁ (by rw [hδ]; exact h₀) hbig' hch'
    (fun x hx => hn x (by rw [← hfc] at hx; exact hx))
  intro z hz
  have hz' := hv z hz
  rw [← hfc, hδ] at hz'
  let := (r.schedule H β R).levelNeZero hs false (depthLevel i (j+1))
  let := (r.schedule H β R).levelNeZero hs false (depthLevel i j)
  change ‖affineField h (o (depthLevel i (j+1))) (u (depthLevel i (j+1))) z-
    affineField δ (o (depthLevel i j)) (u (depthLevel i j)) z‖ ≤ _
  let F := fun a : Fin ((r.schedule H β R).J+1) =>
    letI := (r.schedule H β R).levelNeZero hs false a
    affineField δ (o a) (u a) z
  change ‖affineField h (o (depthLevel i (j+1))) (u (depthLevel i (j+1))) z-
    F (depthLevel i j)‖ ≤ _
  rw [← congrArg F hc]
  exact hz'.trans_eq (by ring)

end SigmaModel.DelRefinementEstimates
