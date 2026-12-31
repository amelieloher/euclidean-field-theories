module

public import SigmaModel.Statements.Step.Formal
public import SigmaModel.Defs.Obs.Tower
import SigmaModel.Proofs.Obs.EdgeLift.Geometry
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# DriftMapContraction, L2418–L2422

The ordinary free-tower difference bound also supplies the distances used
by the formal Step recursions for the two scalar increments.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapContraction

private theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (x - y) := by
  have h (z : {z : Lattice // Periods.plane.proj z = y - x}) : z.val = y - x := z.property
  have : Nonempty {z : Lattice // Periods.plane.proj z = y - x} := ⟨⟨_, rfl⟩⟩
  rw [Periods.dist, show (fun z : {z : Lattice // Periods.plane.proj z = y - x} =>
    euclNorm z.val) = fun _ => euclNorm (y - x) from funext fun z => congrArg _ (h z),
    ciInf_const, ← neg_sub, ObsEdgeLift.euclNorm_neg]

private theorem ordinary_base (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) :
    Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y = fun i => (L : ℤ) * Y i := by
  funext i
  fin_cases i <;> simp [Periods.blockBase, Periods.siteOf, Periods.plane, ordinaryGrid,
    StepGrid.mat, dotProduct, Fin.sum_univ_two]

private theorem ordinary_centre (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (i : Fin 2) :
    (ordinaryGrid φ L).centre Y i = ((L : ℝ) - 1) / 2 + (L : ℝ) * (Y i : ℝ) := by
  fin_cases i <;> simp [StepGrid.centre, StepGrid.twiceCentre, ordinaryGrid,
    StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ordinary_dist_blocks (φ : ℝ → ℝ) (L : ℕ) (Y Z : Lattice) :
    Periods.plane.dist (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y)
      (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Z) =
        (L : ℝ) * euclNorm (Y - Z) := by
  simp only [plane_dist, ordinary_base, euclNorm, Pi.sub_apply, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast]
  conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg L), ← Real.sqrt_mul (sq_nonneg (L : ℝ))]
  congr 1
  ring

private theorem ordinary_dist_base (φ : ℝ → ℝ) (L : ℕ) (hL : 1 ≤ L) (x Y : Lattice) :
    Periods.plane.dist x (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y) ≤
      2 * (ordinaryGrid φ L).centreDist x Y + L := by
  let u := Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y
  let D := (ordinaryGrid φ L).centreDist x Y
  have hd (i : Fin 2) : |(x i : ℝ) - (ordinaryGrid φ L).centre Y i| ≤ D := by
    dsimp only [D, StepGrid.centreDist]
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h (i : Fin 2) : |((x - u) i : ℝ)| ≤ D + ((L : ℝ) - 1) / 2 := by
    have he : ((x - u) i : ℝ) =
        (x i - (ordinaryGrid φ L).centre Y i) + ((L : ℝ) - 1) / 2 := by
      simp only [u, ordinary_base, Pi.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        ordinary_centre]
      ring
    rw [he]
    exact (abs_add_le _ _).trans
      (add_le_add (hd i) (le_of_eq (abs_of_nonneg (by linarith))))
  rw [plane_dist]
  refine (FreeStep.euclNorm_le_latticeSize _).trans ?_
  simp only [FreeStep.latticeSize, Fin.sum_univ_two]
  linarith [h 0, h 1]

private theorem scaled_kernelLe {X Y : Type*} {K : X → Y → ℝ} {d e : X → Y → ℝ}
    {a b c t : ℝ} (h : KernelLe d a K t t) (hDist : ∀ x y, c * e x y ≤ a * d x y + b) :
    KernelLe e c K (Real.exp b * t) (Real.exp b * t) := by
  have hk (x : X) (y : Y) :
      Real.exp (c * e x y) * ‖K x y‖ ≤ Real.exp b * (Real.exp (a * d x y) * ‖K x y‖) := by
    rw [← mul_assoc, ← Real.exp_add, add_comm b]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hDist x y)) (norm_nonneg _)
  constructor
  · intro x
    have hs := ((h.1 x).1.mul_left (Real.exp b)).of_nonneg_of_le (fun _ => by positivity) (hk x)
    refine ⟨hs, (hs.tsum_le_tsum (hk x) ((h.1 x).1.mul_left (Real.exp b))).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.1 x).2 (Real.exp_pos _).le
  · intro y
    have hs := ((h.2 y).1.mul_left (Real.exp b)).of_nonneg_of_le (fun _ => by positivity) (hk · y)
    refine ⟨hs, (hs.tsum_le_tsum (hk · y) ((h.2 y).1.mul_left (Real.exp b))).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.2 y).2 (Real.exp_pos _).le

private theorem edge_weighted' {a t : ℝ} {ε ε' : EdgeCoef}
    (h : ε.DistLe ε' a t) :
    let f := fun p : Lattice × (Fin 2 × Fin 2) =>
      Real.exp (a * euclNorm p.1) * |ε p.1 p.2.1 p.2.2 - ε' p.1 p.2.1 p.2.2|
    Summable f ∧ (∑' p, f p) ≤ t := by
  intro f
  have hS (S : Finset (Lattice × (Fin 2 × Fin 2))) : ∑ p ∈ S, f p ≤ t := by
    classical
    let K := S.image Prod.fst
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (t := K ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)))
      (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩)
      (fun p _ _ => by dsimp [f]; positivity)).trans ?_
    rw [Finset.sum_product]
    simpa only [f, Fintype.sum_prod_type, Finset.mul_sum] using h K
  exact ⟨summable_of_sum_le (fun _ => by dsimp [f]; positivity) hS,
    Real.tsum_le_of_sum_le (fun _ => by dsimp [f]; positivity) hS⟩

private theorem kernelLe_edge_diff {a t : ℝ} {ε ε' : EdgeCoef}
    (h : ε.DistLe ε' a t) :
    KernelLe (fun e f => Periods.plane.dist e.1 f.1) a
      (fun e f => edgeKer ε e f - edgeKer ε' e f) t t := by
  let f := fun p : Lattice × (Fin 2 × Fin 2) =>
    Real.exp (a * euclNorm p.1) * |ε p.1 p.2.1 p.2.2 - ε' p.1 p.2.1 p.2.2|
  obtain ⟨hs, ht⟩ : Summable f ∧ (∑' p, f p) ≤ t := edge_weighted' h
  have hle (q : EdgeOf Lattice → Lattice × (Fin 2 × Fin 2))
      (hq : Function.Injective q) :
      Summable (f ∘ q) ∧ (∑' p, f (q p)) ≤ t := by
    classical
    have hn (p) : 0 ≤ f p := by dsimp [f]; positivity
    refine ⟨hs.comp_injective hq, (Real.tsum_le_of_sum_le (fun p => hn (q p)) ?_).trans ht⟩
    intro S
    rw [← Finset.sum_image (fun _ _ _ _ h => hq h)]
    exact hs.sum_le_tsum _ (fun p _ => hn p)
  constructor
  · intro e
    let q := fun (p : EdgeOf Lattice) => (p.1 - e.1, e.2, p.2)
    have hq : Function.Injective q := by
      intro p p' he
      exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst he))
        (congrArg (fun k : Lattice × (Fin 2 × Fin 2) => k.2.2) he)
    simpa only [plane_dist, ← neg_sub e.1, ObsEdgeLift.euclNorm_neg, Real.norm_eq_abs, edgeKer, f,
      q, Function.comp_def] using hle q hq
  · intro e
    let q := fun (p : EdgeOf Lattice) => (e.1 - p.1, p.2, e.2)
    have hq : Function.Injective q := by
      intro p p' he
      exact Prod.ext (sub_right_inj.mp (congrArg Prod.fst he))
        (congrArg (fun k : Lattice × (Fin 2 × Fin 2) => k.2.1) he)
    simpa only [plane_dist, ← neg_sub _ e.1, ObsEdgeLift.euclNorm_neg, Real.norm_eq_abs, edgeKer, f,
      q, Function.comp_def] using hle q hq

theorem step_distance {φ : ℝ → ℝ} {L : ℕ} (hL : 1 ≤ L)
    {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : 0 ≤ t)
    {O U : StepOps Lattice Lattice} {C C' : Lattice → Lattice → ℝ}
    {ε ε' τ τ' : EdgeCoef}
    (hO : O.IsStep (ordinaryGrid φ L) C ε τ) (hU : U.IsStep (ordinaryGrid φ L) C' ε' τ')
    (hOU : O.DistLe U (ordinaryGrid φ L) a t)
    (hε : ε.DistLe ε' c t) (hτ : τ.DistLe τ' c t) :
    let r := min c (a / (2 * (L : ℝ)))
    (O.sub U).SmallOn (ordinaryGrid φ L) Periods.plane Periods.plane r (Real.exp a * t) := by
  intro r
  let g := ordinaryGrid φ L
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by linarith
  have hr : 0 ≤ r := le_min hc.le (by positivity)
  have hrc : r ≤ c := min_le_left _ _
  have hra : r ≤ a := (min_le_right _ _).trans (div_le_self ha.le (by linarith))
  have hmul : r * (2 * (L : ℝ)) ≤ a :=
    (le_div_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mp (min_le_right _ _)
  have h1 (x Y : Lattice) :
      r * Periods.plane.dist x (Periods.plane.blockBase g Periods.plane Y) ≤
        a * (g.centreDist x Y / (L : ℝ)) + a := by
    have hD : 0 ≤ g.centreDist x Y := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_left (ordinary_dist_base φ L hL x Y) hr).trans ?_
    have h₂ := mul_le_mul_of_nonneg_right hmul (div_nonneg hD hL'.le)
    have he : 2 * (L : ℝ) * (g.centreDist x Y / L) = 2 * g.centreDist x Y := by field_simp
    rw [mul_assoc, he] at h₂
    change r * (2 * g.centreDist x Y + L) ≤ _
    linarith [show r * L ≤ a by nlinarith]
  have hFine (x Y : Lattice) :
      r * Periods.plane.dist x (Periods.plane.blockBase g Periods.plane Y) ≤
        a * g.centreDist x Y + a := by
    have hD : 0 ≤ g.centreDist x Y := Real.sqrt_nonneg _
    exact (h1 x Y).trans (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_self hD hl) ha.le) le_rfl)
  have hBlock (Y Z : Lattice) :
      r * Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y)
        (Periods.plane.blockBase g Periods.plane Z) ≤ a * euclNorm (Y - Z) + a := by
    rw [ordinary_dist_blocks, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show r * L ≤ a by nlinarith) (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right ha.le)
  have hm (x y : Lattice) : r * Periods.plane.dist x y ≤ a * euclNorm (x - y) + a := by
    rw [plane_dist]
    exact (mul_le_mul_of_nonneg_right hra (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right ha.le)
  have hk (x y : Lattice) : r * Periods.plane.dist x y ≤ c * Periods.plane.dist x y + a := by
    rw [plane_dist]
    exact (mul_le_mul_of_nonneg_right hrc (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right ha.le)
  refine ⟨scaled_kernelLe hOU.cov hm, scaled_kernelLe hOU.pred h1, ?_, ?_, ?_, ?_, ?_⟩
  · have hzero : ∀ Y x, (O.sub U).avg Y x = 0 := by
      intro Y x
      simp [StepOps.sub, hO.2.2.1, hU.2.2.1]
    constructor <;> intro x <;> simp [hzero, mul_nonneg (Real.exp_pos a).le ht]
  · simpa only [StepOps.sub, hO.2.2.2.1, hU.2.2.2.1] using
      scaled_kernelLe (kernelLe_edge_diff hε) (fun x y => hk x.1 y.1)
  · simpa only [StepOps.sub, hO.2.2.2.2, hU.2.2.2.2] using
      scaled_kernelLe (kernelLe_edge_diff hτ) (fun x y => hk x.1 y.1)
  · apply scaled_kernelLe hOU.isoM
    intro p q
    cases p with
    | inl p => exact hFine (rowSite p) (rowSite q)
    | inr p => exact hBlock p (rowSite q)
  · exact scaled_kernelLe hOU.isoN (fun p q => hm (Sum.elim rowSite id p) (rowSite q))

end SigmaModel.DriftMapContraction
