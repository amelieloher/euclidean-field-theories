module

public import SigmaModel.Proofs.Stiff.InitialGrid.Pole
public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Pred.Incoming.ScalarHessian
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The energy of unit strength on a square torus

For CompactInitialGrid (P2:L2817, L2993): its folded Laplacian, its invariances, its scalar Hessian
and the exact equality of its matched increments.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic SigmaModel.Pred

namespace SigmaModel.CompactInitialGrid

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- The folded Laplacian. -/
@[expose] noncomputable def lap (R : ℕ) : Matrix (Site R R) (Site R R) ℝ :=
  planeFold R (convKer laplaceForm)

/-- The four unit displacements. -/
@[expose] def nb : Fin 4 → Lattice := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

theorem stepNorm_eq_one_iff (w : Lattice) : stepNorm w = 1 ↔ ∃ i, w = nb i := by
  constructor
  · intro h
    unfold stepNorm at h
    have : (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = -1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) ∨
        (w 0 = 0 ∧ w 1 = -1) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨0, by ext j; fin_cases j <;> simpa [nb]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simpa [nb]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simpa [nb]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simpa [nb]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [nb, stepNorm]

theorem nb_injective : Function.Injective nb := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [nb] at h0 h1 ⊢

theorem laplaceForm_eq (w : Lattice) :
    laplaceForm w = 4 * (if w = 0 then 1 else 0) - ∑ i, if w = nb i then 1 else 0 := by
  have h0 (i : Fin 4) : (0 : Lattice) ≠ nb i := by
    intro h
    have : stepNorm (nb i) = 1 := (stepNorm_eq_one_iff _).mpr ⟨i, rfl⟩
    rw [← h] at this
    simp [stepNorm] at this
  unfold laplaceForm
  by_cases hw : w = 0
  · subst hw
    simp [h0]
  rw [ite_eq_right hw, ite_eq_right hw, mul_zero, zero_sub]
  by_cases h1 : stepNorm w = 1
  · obtain ⟨i, rfl⟩ := (stepNorm_eq_one_iff w).mp h1
    simp [h1, nb_injective.eq_iff]
  · rw [ite_eq_right h1, Finset.sum_eq_zero, neg_zero]
    intro i _
    exact ite_eq_right fun h => h1 ((stepNorm_eq_one_iff w).mpr ⟨i, h⟩)

omit [NeZero R] in
private theorem fibre_indicator (x y : Site R R) (v : Lattice) :
    HasSum (fun z : {z : Lattice // (Periods.square R R).proj z = y} =>
        if (z : Lattice) - (Periods.square R R).lift x = v then (1 : ℝ) else 0)
      (if x + (Periods.square R R).proj v = y then 1 else 0) := by
  let P := Periods.square R R
  have hz (z : Lattice) (h : z - P.lift x = v) : P.proj z = x + P.proj v := by
    rw [← h, map_sub, P.proj_lift]
    abel
  by_cases hy : x + P.proj v = y
  · rw [ite_eq_left hy]
    have hv : P.proj (P.lift x + v) = y := by rw [map_add, P.proj_lift, hy]
    have h := hasSum_single (f := fun z : {z : Lattice // P.proj z = y} =>
      if (z : Lattice) - P.lift x = v then (1 : ℝ) else 0) ⟨_, hv⟩ (fun z h => by
        refine ite_eq_right fun e => h (Subtype.ext ?_)
        change (z : Lattice) = P.lift x + v
        rw [← e, add_sub_cancel])
    simpa using h
  · rw [ite_eq_right hy]
    refine (hasSum_zero (α := ℝ)).congr_fun fun z => ?_
    exact ite_eq_right fun e => hy ((hz _ e).symm.trans z.2)

omit [NeZero R] in
theorem lap_eq (x y : Site R R) :
    lap R x y = 4 * (if x = y then 1 else 0) -
      ∑ i, if x + (Periods.square R R).proj (nb i) = y then 1 else 0 := by
  have h0 := fibre_indicator x y 0
  rw [map_zero, add_zero] at h0
  have h := (h0.mul_left 4).sub
    (hasSum_sum (s := Finset.univ) fun i _ => fibre_indicator x y (nb i))
  refine Eq.trans ?_ h.tsum_eq
  exact tsum_congr fun z => laplaceForm_eq _

theorem sum_lap_mul (f : Site R R → ℝ) (x : Site R R) :
    ∑ y, lap R x y * f y = 4 * f x - ∑ i, f (x + (Periods.square R R).proj (nb i)) := by
  simp only [lap_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ite_mul,
    one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp

theorem lap_row (x : Site R R) : ∑ y, lap R x y = 0 := by
  have := sum_lap_mul (fun _ => 1) x
  simpa using this

omit [NeZero R] in
/-- For sides at least three the four neighbours are distinct and are the sites at distance one. -/
theorem adjacent_iff (hR : 3 ≤ R) (x y : Site R R) :
    siteDist x y = 1 ↔ ∃ i, y = x + (Periods.square R R).proj (nb i) := by
  constructor
  · intro h
    rw [Bg.PathGeometry.dist_comm] at h
    let d := (Periods.square R R).lift (y - x)
    have hd : stepNorm d = 1 := h
    obtain ⟨i, hi⟩ := (stepNorm_eq_one_iff _).mp hd
    refine ⟨i, ?_⟩
    rw [← hi, (Periods.square R R).proj_lift]
    abel
  · rintro ⟨i, rfl⟩
    rw [Bg.PathGeometry.dist_comm]
    have hle : siteDist (x + (Periods.square R R).proj (nb i)) x ≤ 1 := by
      rw [Bg.PathGeometry.dist_comm]
      refine (Bg.PathGeometry.dist_le_of_reduce x _ (nb i) ?_).trans_eq
        ((stepNorm_eq_one_iff _).mpr ⟨i, rfl⟩)
      rw [add_sub_cancel_left]
      rfl
    have hne : siteDist (x + (Periods.square R R).proj (nb i)) x ≠ 0 := by
      rw [Ne, Bg.PathGeometry.dist_zero_iff, add_eq_left]
      have : Fact (1 < R) := ⟨by omega⟩
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases i <;> simp [nb, Periods.square] at h1 h2
    omega

omit [NeZero R] in
theorem nb_site_injective (hR : 3 ≤ R) :
    Function.Injective fun i => (Periods.square R R).proj (nb i) := by
  have : Fact (2 < R) := ⟨by omega⟩
  have : Fact (1 < R) := ⟨by omega⟩
  have h1 : (-1 : ZMod R) ≠ 1 := ZMod.neg_one_ne_one
  intro i j h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [nb, Periods.square, h1, h1.symm] at a b ⊢

theorem torusEnergy_one (q : Config (Site R R) n) :
    torusEnergy 1 q = ∑ x, ∑ i,
      ‖(q x : Amb n) - q (x + (Periods.square R R).proj (nb i))‖ ^ 2 / 4 := by
  let P := Periods.square R R
  have hE : torusEnergy 1 q = ∑ μ : Fin 2, ∑ x,
      1 / 2 * ‖(q x : Amb n) - q (x + step R R μ)‖ ^ 2 := by
    unfold torusEnergy energyOn bondsMeeting bondEnergy
    exact Finset.sum_congr rfl fun μ _ => by
      rw [Finset.union_eq_left.mpr (Finset.subset_univ _)]
  have hflip (a b : Site R R) (hab : a + b = 0) :
      ∑ x, ‖(q x : Amb n) - q (x + b)‖ ^ 2 = ∑ x, ‖(q x : Amb n) - q (x + a)‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => ?_
    change _ = ‖(q (x + b) : Amb n) - q (x + b + a)‖ ^ 2
    rw [add_assoc, add_comm b, hab, add_zero, norm_sub_rev]
  have e1 : P.proj (nb 0) = step R R 0 := by simp [P, nb, Periods.square, step]
  have e3 : P.proj (nb 2) = step R R 1 := by simp [P, nb, Periods.square, step]
  have e2 : P.proj (nb 0) + P.proj (nb 1) = 0 := by
    rw [← map_add, show nb 0 + nb 1 = 0 by ext j; fin_cases j <;> simp [nb], map_zero]
  have e4 : P.proj (nb 2) + P.proj (nb 3) = 0 := by
    rw [← map_add, show nb 2 + nb 3 = 0 by ext j; fin_cases j <;> simp [nb], map_zero]
  rw [hE]
  conv_rhs => rw [Finset.sum_comm]
  rw [Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [← Finset.mul_sum, ← Finset.sum_div]
  change _ = (∑ x, ‖(q x : Amb n) - q (x + P.proj (nb 0))‖ ^ 2) / 4 +
    (∑ x, ‖(q x : Amb n) - q (x + P.proj (nb 1))‖ ^ 2) / 4 +
    (∑ x, ‖(q x : Amb n) - q (x + P.proj (nb 2))‖ ^ 2) / 4 +
    (∑ x, ‖(q x : Amb n) - q (x + P.proj (nb 3))‖ ^ 2) / 4
  rw [hflip _ _ e2, hflip _ _ e4, e1, e3]
  ring

theorem torusEnergy_eq_quadratic (q : Config (Site R R) n) :
    torusEnergy 1 q = spinQuadratic (lap R) q := by
  rw [torusEnergy_one, spinQuadratic, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_lap_mul, real_inner_self_eq_norm_sq, spin_norm, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [norm_sub_sq_real, spin_norm]
  ring

theorem torusEnergy_fun :
    (fun q : Config (Site R R) n => torusEnergy 1 q) = spinQuadratic (lap R) :=
  funext torusEnergy_eq_quadratic

theorem torusEnergy_div (b : ℝ) (hb : b ≠ 0) (q : Config (Site R R) n) :
    torusEnergy b q / b = torusEnergy 1 q := by
  have h : torusEnergy b q = b * torusEnergy 1 q := by
    unfold torusEnergy energyOn bondEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, mul_div_cancel_left₀ _ hb]

/-- A permutation of sites which keeps the neighbours keeps the energy. -/
theorem torusEnergy_perm (σ : Site R R ≃ Site R R) (τ' : Fin 4 ≃ Fin 4)
    (h : ∀ x i, σ (x + (Periods.square R R).proj (nb i)) =
      σ x + (Periods.square R R).proj (nb (τ' i)))
    (q : Config (Site R R) n) : torusEnergy 1 (fun x => q (σ x)) = torusEnergy 1 q := by
  rw [torusEnergy_one, torusEnergy_one]
  refine Fintype.sum_equiv σ _ _ fun x => Fintype.sum_equiv τ' _ _ fun i => ?_
  rw [h]

theorem torusEnergy_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    torusEnergy 1 (rotConfig a q) = torusEnergy 1 q := by
  rw [torusEnergy_eq_quadratic, torusEnergy_eq_quadratic, quadratic_invariant]

theorem torusEnergy_symmetry (τ : ℝ) :
    ReferenceSymmetry τ (fun q : Config (Site R R) n => torusEnergy 1 q) := by
  refine ⟨fun a q _ => ?_, fun q _ => ?_, fun q _ => ?_⟩
  · exact torusEnergy_perm (Equiv.addRight a) (Equiv.refl _) (fun x i => add_right_comm _ _ _) q
  · refine torusEnergy_perm (((Equiv.neg (ZMod R)).prodCongr (Equiv.refl (ZMod R))))
      (Equiv.swap 0 1) (fun x i => ?_) q
    have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    fin_cases i <;> refine Prod.ext ?_ ?_ <;>
      simp [nb, Periods.square, h2, h3, add_comm]
  · have hs : ∀ x : Site R R, (Equiv.prodComm (ZMod R) (ZMod R)) x = (x.2, x.1) := fun _ => rfl
    refine torusEnergy_perm (Equiv.prodComm (ZMod R) (ZMod R))
      ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun x i => ?_) q
    have a0 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 0 = 2 := by decide
    have a1 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 1 = 3 := by decide
    have a2 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 2 = 0 := by decide
    have a3 : ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) 3 = 1 := by decide
    rw [hs, hs]
    refine Prod.ext ?_ ?_ <;> fin_cases i <;> simp [nb, Periods.square, a0, a1, a2, a3]

theorem torusEnergy_invariant (τ : ℝ) :
    Invariant τ (fun q : Config (Site R R) n => torusEnergy 1 q) := by
  refine ⟨?_, fun a q _ => torusEnergy_rot a q⟩
  rw [torusEnergy_fun]
  exact quadratic_smooth (lap R)

theorem torusEnergy_hessian (hR : 3 ≤ R) (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    IsScalarHessian (fun q : Config (Site R R) n => torusEnergy 1 q) (lap R) := by
  have h := torusEnergy_invariant (R := R) (n := n) τ
  obtain ⟨K, hK⟩ := exists_scalarHessian (by omega) hτ h
  obtain ⟨_, hrow⟩ := CutScalarHessian.proof n R hn hR τ hτ _ K h.smooth h.rot hK
  have hsym (i j : Site R R) : lap R j i = lap R i j := by
    rw [lap_eq, lap_eq]
    congr 1
    · simp only [eq_comm]
    have he (a b : Site R R) : (∑ k : Fin 4,
        if a + (Periods.square R R).proj (nb k) = b then (1 : ℝ) else 0) =
        ∑ k : Fin 4, if siteDist a b = 1 ∧ b = a + (Periods.square R R).proj (nb k)
          then 1 else 0 := by
      refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨(adjacent_iff hR a b).mpr ⟨k, h.symm⟩, h.symm⟩, fun h => h.2.symm⟩
    have hcount (a b : Site R R) : (∑ k : Fin 4,
        if a + (Periods.square R R).proj (nb k) = b then (1 : ℝ) else 0) =
        if siteDist a b = 1 then 1 else 0 := by
      split_ifs with hab
      · obtain ⟨k, hk⟩ := (adjacent_iff hR a b).mp hab
        rw [Finset.sum_eq_single k]
        · exact ite_eq_left hk.symm
        · intro l _ hl
          exact ite_eq_right fun e => hl (nb_site_injective hR (add_left_cancel (e.trans hk)))
        · simp
      · refine Finset.sum_eq_zero fun k _ => ite_eq_right fun e => hab ?_
        exact (adjacent_iff hR a b).mpr ⟨k, e.symm⟩
    rw [hcount, hcount, Bg.PathGeometry.dist_comm]
  have hoff (i j : Site R R) (hij : i ≠ j) : K i j = lap R i j := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let e : Sph n := ⟨EuclideanSpace.single a (1 : ℝ), by simp⟩
    let u : Bg.SpinTangent e := ⟨EuclideanSpace.single b (1 : ℝ), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e, EuclideanSpace.inner_single_left, hab]⟩
    have hu : inner ℝ (u : Amb n) (u : Amb n) = (1 : ℝ) := by
      change inner ℝ (EuclideanSpace.single b (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) = 1
      rw [real_inner_self_eq_norm_sq, PiLp.norm_single]
      simp
    have h1 := hK e i j u u
    rw [torusEnergy_fun, quadratic_hessian_offdiag (lap R) e i j hij u u, hu, mul_one,
      mul_one, hsym i j] at h1
    linarith
  have hKl : K = lap R := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 := hrow i
      have h2 := lap_row i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
      have h3 : ∑ y ∈ Finset.univ.erase i, K i y = ∑ y ∈ Finset.univ.erase i, lap R i y :=
        Finset.sum_congr rfl fun y hy => hoff i y (Finset.ne_of_mem_erase hy).symm
      linarith
    · exact hoff i j hij
  rwa [hKl] at hK

private theorem energy_dist (hR : 3 ≤ R) (q : Config (Site R R) n) :
    torusEnergy 1 q = ∑ x, ∑ y, if siteDist x y = 1 then
      ‖(q x : Amb n) - q y‖ ^ 2 / 4 else 0 := by
  rw [torusEnergy_one]
  refine Finset.sum_congr rfl fun x => fun _ => ?_
  refine Finset.sum_bij_ne_zero (fun i _ _ => x + (Periods.square R R).proj (nb i))
    (fun _ _ _ => Finset.mem_univ _) (fun i _ _ j _ _ h => ?_) (fun y _ hy => ?_)
    (fun i _ _ => ?_)
  · exact nb_site_injective hR (add_left_cancel h)
  · obtain ⟨hd, h0⟩ := ite_ne_right_iff.mp hy
    obtain ⟨i, hi⟩ := (adjacent_iff hR x y).mp hd
    exact ⟨i, Finset.mem_univ _, by rwa [← hi], hi.symm⟩
  · rw [ite_eq_left ((adjacent_iff hR x _).mpr ⟨i, rfl⟩)]

/-- The energy has the same increments on matched neighbourhoods. -/
theorem torusEnergy_match (hR : 3 ≤ R) (hR' : 3 ≤ R') {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {s : ℕ} (hs : 1 ≤ s) (m : Match A A' s)
    {q₀ q₁ : Config (Site R R) n} {v₀ v₁ : Config (Site R' R') n}
    (h : ∀ x ∉ A, q₀ x = q₁ x) (h' : ∀ x ∉ A', v₀ x = v₁ x)
    (a₀ : m.agree q₀ v₀) (a₁ : m.agree q₁ v₁) :
    torusEnergy 1 q₁ - torusEnergy 1 q₀ = torusEnergy 1 v₁ - torusEnergy 1 v₀ := by
  have key {S : ℕ} [NeZero S] (hS : 3 ≤ S) (B : Finset (Site S S))
      (p₀ p₁ : Config (Site S S) n) (hp : ∀ x ∉ B, p₀ x = p₁ x) :
      torusEnergy 1 p₁ - torusEnergy 1 p₀ =
        ∑ x : neighbourhood B s, ∑ y : neighbourhood B s,
          if siteDist (x : Site S S) (y : Site S S) = 1 then
            ‖(p₁ x : Amb n) - p₁ y‖ ^ 2 / 4 - ‖(p₀ x : Amb n) - p₀ y‖ ^ 2 / 4 else 0 := by
    let f (x y : Site S S) : ℝ := if siteDist x y = 1 then
      ‖(p₁ x : Amb n) - p₁ y‖ ^ 2 / 4 - ‖(p₀ x : Amb n) - p₀ y‖ ^ 2 / 4 else 0
    have hmem (x y : Site S S) (hf : f x y ≠ 0) :
        x ∈ neighbourhood B s ∧ y ∈ neighbourhood B s := by
      obtain ⟨hd, hne⟩ := ite_ne_right_iff.mp hf
      have hB : x ∈ B ∨ y ∈ B := by
        by_contra hc
        rw [not_or] at hc
        rw [hp x hc.1, hp y hc.2, sub_self] at hne
        exact hne rfl
      have self (z : Site S S) (hz : z ∈ B) : z ∈ neighbourhood B s := by
        simp only [neighbourhood, Finset.mem_filter_univ]
        exact ⟨z, hz, ((Bg.PathGeometry.dist_zero_iff z z).mpr rfl).le.trans (Nat.zero_le _)⟩
      have next (z w : Site S S) (hw : w ∈ B) (hzw : siteDist z w = 1) :
          z ∈ neighbourhood B s := by
        simp only [neighbourhood, Finset.mem_filter_univ]
        exact ⟨w, hw, hzw.le.trans hs⟩
      rcases hB with hx | hy
      · exact ⟨self x hx, next y x hx (by rw [Bg.PathGeometry.dist_comm]; exact hd)⟩
      · exact ⟨next x y hy hd, self y hy⟩
    have e : torusEnergy 1 p₁ - torusEnergy 1 p₀ = ∑ x, ∑ y, f x y := by
      rw [energy_dist hS, energy_dist hS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      split_ifs <;> ring
    rw [e, Finset.sum_coe_sort (neighbourhood B s)
      (fun x => ∑ y : neighbourhood B s, f x y)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm.trans
      (Finset.sum_congr rfl fun x _ => ?_)
    · exact Finset.sum_eq_zero fun y _ => by
        by_contra hf
        exact hx (hmem x y hf).1
    · rw [Finset.sum_coe_sort (neighbourhood B s) (fun y => f x y)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      by_contra hf
      exact hy (hmem x y hf).2
  rw [key hR A q₀ q₁ h, key hR' A' v₀ v₁ h']
  refine Fintype.sum_equiv m.equiv _ _ fun x => Fintype.sum_equiv m.equiv _ _ fun y => ?_
  rw [a₁ x, a₁ y, a₀ x, a₀ y]
  exact if_congr (m.adjacency x y).symm rfl rfl

end SigmaModel.CompactInitialGrid
