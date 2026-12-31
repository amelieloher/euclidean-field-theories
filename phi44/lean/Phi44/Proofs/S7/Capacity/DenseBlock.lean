module

public import Phi44.Proofs.S7.Capacity.SlabAbsorption
public import Phi44.Proofs.S7.Capacity.OscillationDensity
public import Phi44.Proofs.S7.Capacity.CellAffine
import Phi44.Proofs.S7.Capacity.SlabCell
import Phi44.Proofs.S7.Capacity.RectanglePartition
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Capacity.RectanglePoincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted oscillation on a block of rectangular cells

The rectangular Neumann inequality and the affine approximation give
the dense-block estimate of paper lines 1135–1150.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem capacity_chart_cube_card (b : ℕ) :
    (Fintype.piFinset (fun _ : Fin 4 => range b)).card = b ^ 4 := by
  simp [Fintype.card_piFinset]

/-- Sum the cell estimate over the block. The error on the block is
the common per-site error times the number of fine sites. -/
public theorem capacity_dense_block_of (hP : NeumannPoincare.box.Stmt) {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∃ D > (0 : ℝ),
    ∀ {b N : ℕ} [NeZero b] [NeZero N] (_hb : Odd b) {R : ℕ} (_hR : 0 < R) (_hRb : R ≤ b)
      (y : TorusSite N) (w u f : TorusField (b * N)) (_hw : IsWeight w)
      {d A g : ℝ} (_hd : 0 < d) (_hA : 0 ≤ A)
      (_hpair : ∀ x, inBlock b y x → ∀ x',
        |f x' - f x| ≤ torusDist x x' * Real.exp ((r / 8) * torusDist x x') * g)
      (_haff : ∀ p : Fin 4 → ℕ, (∀ i, p i < b) → ∀ v : Site,
        capacityOffsetSize v ≤ 10 * (R : ℝ) → ∀ k : Fin 4,
        let F (z : Site) := f (capacityOffsetSite b y (capacityChartOffset b p + z))
        |F (v + Pi.single k 1) - F v - (F (Pi.single k 1) - F 0)| ≤
          A * Real.sqrt (capacityOffsetSize v)),
      let z := u - f
      let E := A * (10 * (R : ℝ)) * Real.sqrt (10 * (R : ℝ))
      capacityBlockP r w f y ≤
        (3 * B / d ^ 2) * (∑ x ∈ univ.filter (inBlock b y), w x * u x ^ 2) +
        (3 * B / d ^ 2 * (2 * (R : ℝ) ^ 2)) *
          (∑ x ∈ univ.filter (inBlock b y), ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2) +
        ((3 * B / d ^ 2 + B) * E ^ 2 +
          (D * (4 * d + 1) / R + B * Real.exp (-(r / 4) * R)) * g ^ 2) * (b : ℝ) ^ 4 := by
  obtain ⟨B, hB, hnear⟩ := capacity_density_of_affine hr
  obtain ⟨D, hD, hfar⟩ := capacity_density_of_pair hr
  refine ⟨B, hB, D, hD, ?_⟩
  intro b N _ _ hb R hR hRb y w u f hw d A g hd hA hpair haff z E
  obtain ⟨n, lo, hi, σ, _, hlen, hσ, hfib⟩ := capacity_exists_partition hR hRb
  let X := capacityChartPoint (b := b) y
  let cells := Fintype.piFinset (fun _ : Fin 4 => range n)
  let U (τ : Fin 4 → ℕ) := capacityRectangle (fun i => lo (τ i)) (fun i => hi (τ i))
  let dens := capacityOscillationDensity r f
  let q := 3 * B / d ^ 2
  let K := (q + B) * E ^ 2 + (D * (4 * d + 1) / R + B * Real.exp (-(r / 4) * R)) * g ^ 2
  have hxBlock (p : Fin 4 → ℕ) (hp : ∀ i, p i < b) : inBlock b y (X p) := by
    by_contra hn
    let F (x : TorusSite (b * N)) : ℝ := if inBlock b y x then 0 else 1
    have hc := capacity_sum_block_chart hb y F
    have hz : ∑ x ∈ univ.filter (inBlock b y), F x = 0 := by
      exact sum_eq_zero fun x hx => ite_eq_left (mem_filter.mp hx).2
    have hp' : p ∈ Fintype.piFinset (fun _ : Fin 4 => range b) :=
      Fintype.mem_piFinset.mpr fun i => mem_range.mpr (hp i)
    have hpos := single_le_sum (f := fun z => F (X z)) (fun z _ => by
      dsimp only [F]; split <;> norm_num) hp'
    rw [hc, hz] at hpos
    have hbad : F (X p) = 1 := ite_eq_right hn
    linarith only [hpos, hbad]
  have hcell (τ : Fin 4 → ℕ) (hτ : τ ∈ cells) :
      ∑ p ∈ U τ, w (X p) * dens (X p) ≤
        q * (∑ p ∈ U τ, w (X p) * u (X p) ^ 2) +
        (q * (2 * (R : ℝ) ^ 2)) * (∑ p ∈ U τ, ∑ k : Fin 4, (z (X p + unitSite k) - z (X p)) ^ 2) +
        K * (U τ).card := by
    have hτ' (i : Fin 4) : τ i < n := mem_range.mp (Fintype.mem_piFinset.mp hτ i)
    have hlt (i : Fin 4) := (hlen (τ i) (hτ' i)).1
    have hlower (i : Fin 4) := (hlen (τ i) (hτ' i)).2.1
    have hupper (i : Fin 4) := (hlen (τ i) (hτ' i)).2.2
    have hpc (p : Fin 4 → ℕ) (hp : p ∈ U τ) (i : Fin 4) : p i < b :=
      (hfib (τ i) (hτ' i) (p i) ((capacity_mem_rectangle.mp hp i).1)
        ((capacity_mem_rectangle.mp hp i).2)).1
    have hlo : (lo ∘ τ) ∈ U τ := capacity_mem_rectangle.mpr fun i => ⟨le_rfl, hlt i⟩
    let a (k : Fin 4) := f (X (lo ∘ τ) + unitSite k) - f (X (lo ∘ τ))
    have ha := capacity_cell_affine y (R := R) (lo := lo ∘ τ) (hi := hi ∘ τ)
      f hupper hA (haff _ (hpc _ hlo))
    have hpair' (p : Fin 4 → ℕ) (hp : p ∈ U τ) := hpair (X p) (hxBlock p (hpc p hp))
    have hh := capacity_slab_cell hR hlt hlower hd
      (capacity_rectangle_poincare_of hP hlt R hupper)
      (f ∘ X) (z ∘ X) (w ∘ X) (dens ∘ X) a hB.le
      (show 0 ≤ B * E ^ 2 + B * Real.exp (-(r / 4) * R) * g ^ 2 by positivity)
      (fun p _ => hw (X p)) (fun p _ => capacity_density_nonneg r f (X p))
      (fun p hp => hfar (b * N) f (X p) g (hpair' p hp))
      (fun p hp => (hnear (b * N) f (X p) g E (∑ k, a k ^ 2) R
        (sum_nonneg fun _ _ => sq_nonneg _) (hpair' p hp) (ha p hp).2).trans_eq (by ring))
      (fun p hp => by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (ha p hp).1 2
        rwa [sq_abs] at hsq)
    have hstep (p : Fin 4 → ℕ) (k : Fin 4) : X (p + Pi.single k 1) = X p + unitSite k :=
      capacity_chart_step y p k
    simp only [Function.comp_apply] at hh
    have hg : (∑ p ∈ U τ, ∑ k : Fin 4, (z (X (p + Pi.single k 1)) - z (X p)) ^ 2) =
        ∑ p ∈ U τ, ∑ k : Fin 4, (z (X p + unitSite k) - z (X p)) ^ 2 :=
      sum_congr rfl fun p _ => sum_congr rfl fun k _ => by rw [hstep]
    rw [hg] at hh
    have huz (p : Fin 4 → ℕ) : f (X p) + z (X p) = u (X p) := by
      change f (X p) + (u (X p) - f (X p)) = _
      ring
    simp only [huz] at hh
    exact hh.trans_eq (by dsimp only [K, q, E, U]; ring)
  have hc : ∑ τ ∈ cells, ((U τ).card : ℝ) = (b : ℝ) ^ 4 := by
    have hh := capacity_sum_rectangle_partition hσ hfib (fun _ => (1 : ℝ))
    simpa only [cells, U, sum_const, nsmul_eq_mul, mul_one,
      capacity_chart_cube_card, Nat.cast_pow] using hh.symm
  have hsum (F : TorusSite (b * N) → ℝ) :
      ∑ τ ∈ cells, ∑ p ∈ U τ, F (X p) = ∑ x ∈ univ.filter (inBlock b y), F x :=
    (capacity_sum_rectangle_partition hσ hfib (F ∘ X)).symm.trans (capacity_sum_block_chart hb y F)
  calc
    _ = ∑ τ ∈ cells, ∑ p ∈ U τ, w (X p) * dens (X p) := by
      rw [hsum (fun x => w x * dens x)]
      simp only [capacityBlockP, dens, capacityOscillationDensity, mul_sum, mul_assoc]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [← neg_sub (f x) (f z), neg_sq]
    _ ≤ _ := sum_le_sum hcell
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, hc]
      rw [hsum (fun x => w x * u x ^ 2), hsum (fun x => ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2)]

end Phi44.Proofs
