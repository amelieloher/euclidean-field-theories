module

public import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-!
# Uniform absolute kernel bounds for the formal expansion
L1962–L1963. For a fixed side the regular-step estimates imply the hypotheses
of FormalBounds, with a possibly smaller positive rate in fine units.
-/

public section

namespace SigmaModel.FormalContraction

open Classical ObsTorus ObsEnergy
open scoped Matrix

theorem kernel_reweight {A B : Type} {K : A → B → ℝ} {d e : A → B → ℝ}
    {a b q r s : ℝ} (hK : KernelLe d b K r s)
    (h : ∀ x y, a * e x y ≤ b * d x y + q) :
    KernelLe e a K (Real.exp q * r) (Real.exp q * s) := by
  have bound {U : Type} {f : U → ℝ} {g g' : U → ℝ} {R : ℝ}
      (hf : Summable (fun u => Real.exp (b * g u) * ‖f u‖) ∧
        ∑' u, Real.exp (b * g u) * ‖f u‖ ≤ R)
      (he : ∀ u, a * g' u ≤ b * g u + q) :
      Summable (fun u => Real.exp (a * g' u) * ‖f u‖) ∧
        ∑' u, Real.exp (a * g' u) * ‖f u‖ ≤ Real.exp q * R := by
    have hle (u : U) : Real.exp (a * g' u) * ‖f u‖ ≤
        Real.exp q * (Real.exp (b * g u) * ‖f u‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_comm q]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he u)) (norm_nonneg _)
    have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hle (hf.1.mul_left _)
    refine ⟨hsum, (hsum.tsum_le_tsum hle (hf.1.mul_left _)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.2 (Real.exp_nonneg _)
  exact ⟨fun x => bound (hK.1 x) (h x), fun y => bound (hK.2 y) (fun x => h x y)⟩

theorem kernel_rate_mono {A B : Type} {K : A → B → ℝ} {d : A → B → ℝ}
    {a b r s : ℝ} (hK : KernelLe d b K r s) (ha : a ≤ b) (hD : ∀ x y, 0 ≤ d x y) :
    KernelLe d a K r s := by
  simpa using kernel_reweight (q := 0) hK
    (fun x y => (mul_le_mul_of_nonneg_right ha (hD x y)).trans_eq (add_zero _).symm)

theorem kernel_bound_mono {A B : Type} {K : A → B → ℝ} {d : A → B → ℝ}
    {a r s R S : ℝ} (hK : KernelLe d a K r s) (hr : r ≤ R) (hs : s ≤ S) :
    KernelLe d a K R S :=
  ⟨fun x => ⟨(hK.1 x).1,(hK.1 x).2.trans hr⟩, fun y => ⟨(hK.2 y).1,(hK.2 y).2.trans hs⟩⟩

private theorem sum_row_kernel {A B D : Type} {K : A ⊕ B → D → ℝ}
    {d : A ⊕ B → D → ℝ} {a r₁ r₂ s₁ s₂ : ℝ}
    (h₁ : KernelLe (fun x y => d (.inl x) y) a (fun x y => K (.inl x) y) r₁ s₁)
    (h₂ : KernelLe (fun x y => d (.inr x) y) a (fun x y => K (.inr x) y) r₂ s₂) :
    KernelLe d a K (max r₁ r₂) (s₁ + s₂) := by
  constructor
  · intro x
    cases x with
    | inl x => exact ⟨(h₁.1 x).1,(h₁.1 x).2.trans (le_max_left _ _)⟩
    | inr x => exact ⟨(h₂.1 x).1,(h₂.1 x).2.trans (le_max_right _ _)⟩
  · intro y
    let f := fun x => Real.exp (a * d x y) * ‖K x y‖
    have hs₁ : Summable (f ∘ Sum.inl) := (h₁.2 y).1
    have hs₂ : Summable (f ∘ Sum.inr) := (h₂.2 y).1
    exact ⟨hs₁.sum f hs₂, (hs₁.tsum_sum hs₂).le.trans (add_le_add (h₁.2 y).2 (h₂.2 y).2)⟩

theorem smallOn_rate_mono {g : StepGrid} {O : StepOps Lattice Lattice} {a b t : ℝ}
    (h : O.SmallOn g Periods.plane Periods.plane b t) (ha : a ≤ b) :
    O.SmallOn g Periods.plane Periods.plane a t :=
  ⟨kernel_rate_mono h.cov ha plane_dist_nonneg,
    kernel_rate_mono h.pred ha (fun _ _ => plane_dist_nonneg _ _),
    kernel_rate_mono h.avg ha (fun _ _ => plane_dist_nonneg _ _),
    kernel_rate_mono h.root ha (fun _ _ => plane_dist_nonneg _ _),
    kernel_rate_mono h.root' ha (fun _ _ => plane_dist_nonneg _ _),
    kernel_rate_mono h.isoM ha (fun _ _ => plane_dist_nonneg _ _),
    kernel_rate_mono h.isoN ha (fun _ _ => plane_dist_nonneg _ _)⟩

theorem smallOn_bound_mono {g : StepGrid} {O : StepOps Lattice Lattice} {a t B : ℝ}
    (h : O.SmallOn g Periods.plane Periods.plane a t) (ht : t ≤ B) :
    O.SmallOn g Periods.plane Periods.plane a B :=
  ⟨kernel_bound_mono h.cov ht ht, kernel_bound_mono h.pred ht ht,
    kernel_bound_mono h.avg ht ht, kernel_bound_mono h.root ht ht,
    kernel_bound_mono h.root' ht ht, kernel_bound_mono h.isoM ht ht,
    kernel_bound_mono h.isoN ht ht⟩

private theorem plane_base (g : StepGrid) (Y : Lattice) :
    Periods.plane.blockBase g Periods.plane Y = g.mat *ᵥ Y := by
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

theorem regular_smallOn (𝒞 : StepClass) (hValid : 𝒞.IsValid)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (a₀ cP BP cC BC : ℝ) (ha₀ : 0 < a₀)
    (hcP : 0 < cP) (_hBP : 0 < BP) (hcC : 0 < cC) (_hBC : 0 < BC) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ a₀ ∧ 0 < B ∧ ∀ (g : StepGrid), g.side = ℓ →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
        (ε ε' : EdgeCoef),
      O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
      KernelLe (fun x Y => g.centreDist x Y / g.side) cP O.pred BP (BP * (g.side : ℝ)^2) →
      KernelLe (fun x y => euclNorm (x - y)) cC O.cov BC BC →
      O.SmallOn g Periods.plane Periods.plane a B := by
  let b := min a₀ (min 𝒞.c (min cP cC))
  let a := b / (ℓ : ℝ)
  have hb : 0 < b := lt_min ha₀ (lt_min hValid.c_pos (lt_min hcP hcC))
  have hle1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := div_le_self hb.le hle1
  have habc : a ≤ 𝒞.c := hab.trans ((min_le_right _ _).trans (min_le_left _ _))
  have habC : a ≤ cC := hab.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hbP : b ≤ cP := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hbc : b ≤ 𝒞.c := (min_le_right _ _).trans (min_le_left _ _)
  let N := 1 + ((blockBox ℓ).card : ℝ)
  let Bp := max (Real.exp b * BP) (Real.exp b * (BP * (ℓ : ℝ)^2))
  let Bq := N * Real.exp (a * (2 * ℓ))
  let Bm := max (max (Real.exp b * (𝒞.B / (ℓ : ℝ))) (Real.exp 0 * 𝒞.B))
    (Real.exp b * (𝒞.B * (ℓ : ℝ)) + Real.exp 0 * 𝒞.B)
  let B := max 1 (max BC (max 𝒞.B (max Bp (max Bq Bm))))
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) (blockBox ℓ).card]
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a,B,ha,hab.trans (min_le_left _ _),hB,?_⟩
  intro g hside O κ C ε ε' hO hP hC
  have hg := hO.grid.lawful
  have haℓ : a * (g.side : ℝ) = b := by rw [hside]; dsimp [a]; field_simp
  have hdist (x y : Lattice) : Periods.plane.dist x y = euclNorm (x-y) := by
    rw [plane_dist_eq, ← ObsTorus.euclNorm_neg, neg_sub]
  have hbase (x Y : Lattice) : a * Periods.plane.dist x
      (Periods.plane.blockBase g Periods.plane Y) ≤
        b * (g.centreDist x Y / g.side) + b := by
    rw [hdist, plane_base]
    refine (mul_le_mul_of_nonneg_left (base_displacement hg x Y) ha.le).trans_eq ?_
    have hside0 : (g.side : ℝ) ≠ 0 := by exact_mod_cast hg.side_pos.ne'
    rw [mul_add, haℓ, ← haℓ]
    field_simp
  have he (Y Z : Lattice) : a * Periods.plane.dist
      (Periods.plane.blockBase g Periods.plane Y) (Periods.plane.blockBase g Periods.plane Z) =
      b * euclNorm (Y-Z) := by
    rw [hdist, plane_base, plane_base, ← Matrix.mulVec_sub, norm_mat hg, ← mul_assoc, haℓ]
  have hc1 := kernel_rate_mono hC habC (fun _ _ => Real.sqrt_nonneg _)
  have hr := kernel_rate_mono hO.bounded.root habc (fun _ _ => Real.sqrt_nonneg _)
  have hr' := kernel_rate_mono hO.bounded.root' habc (fun _ _ => Real.sqrt_nonneg _)
  have hn := kernel_rate_mono hO.bounded.isoN habc (fun _ _ => Real.sqrt_nonneg _)
  have hp := kernel_reweight (q := b) hP (fun x Y => (hbase x Y).trans (add_le_add
    (mul_le_mul_of_nonneg_right hbP (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
    le_rfl))
  have hmf := kernel_reweight (q := b) hO.bounded.isoM_fine
    (fun x Y => (hbase (rowSite x) (rowSite Y)).trans (add_le_add
      (mul_le_mul_of_nonneg_right hbc (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
      le_rfl))
  have hmc := kernel_reweight (q := 0) hO.bounded.isoM_coarse
    (fun Y r => (he Y (rowSite r)).le.trans
      ((mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _)).trans_eq (add_zero _).symm))
  have hM := sum_row_kernel
    (K := O.isoM)
    (d := fun ρ r => Periods.plane.dist (Sum.elim rowSite
      (Periods.plane.blockBase g Periods.plane) ρ)
      (Periods.plane.blockBase g Periods.plane (rowSite r))) hmf hmc
  have hcard : (Fintype.card g.block : ℝ) ≤ N := by
    have h := block_card_le hg
    rw [hside] at h
    exact (Nat.cast_le.mpr h).trans (by dsimp [N]; linarith)
  have hQ := avg_bound (T := Periods.plane) (T' := Periods.plane)
    hO.grid (plane_coarse g) ha.le hN hcard
  rw [foldKernel_id (lift := Periods.plane.lift) (proj := Periods.plane.proj)
    (fun _ => rfl) (fun _ => rfl)] at hQ
  rw [← hO.step.2.2.1] at hQ
  have hBCB : BC ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBR : 𝒞.B ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hBp : Bp ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBq : Bq ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hBm : Bm ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show Periods.plane.dist = fun x y => euclNorm (x-y) from funext fun x => funext (hdist x)]
    exact kernel_bound_mono hc1 hBCB hBCB
  · apply kernel_bound_mono hp ((le_max_left _ _).trans hBp)
    rw [hside]
    exact (le_max_right _ _).trans hBp
  · apply kernel_bound_mono hQ <;> simpa only [hside] using hBq
  · simpa [hdist] using kernel_bound_mono hr hBR hBR
  · simpa [hdist] using kernel_bound_mono hr' hBR hBR
  · apply kernel_bound_mono hM <;> rw [hside]
    · exact (le_max_left _ _).trans hBm
    · exact (le_max_right _ _).trans hBm
  · simpa [hdist] using kernel_bound_mono hn hBR hBR

theorem class_smallOn (hCov : Covariance.Stmt) (𝒞 : StepClass) (hValid : 𝒞.IsValid)
    (cP BP : ℝ) (hcP : 0 < cP) (hBP : 0 < BP)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ a₀ ∧ 0 < B ∧ ∀ (g : StepGrid), g.side = ℓ →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
        (ε ε' : EdgeCoef),
      O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
      KernelLe (fun x Y => g.centreDist x Y / g.side) cP O.pred BP (BP * (g.side : ℝ)^2) →
      O.SmallOn g Periods.plane Periods.plane a B := by
  obtain ⟨cC, BC, hcC, hBC, hC⟩ := hCov 𝒞.A 𝒞.F ℓ
  obtain ⟨a,B,ha,ha',hB,h⟩ := regular_smallOn 𝒞 hValid ℓ hℓ a₀ cP BP cC BC
    ha₀ hcP hBP hcC hBC
  refine ⟨a,B,ha,ha',hB,?_⟩
  intro g hg O κ C ε ε' hO hP
  obtain ⟨_,D,hD,hUnique,hBound,_,_,_,_⟩ := hC g hO.grid hg κ hO.form
  have hEq := hUnique C hO.cov
  apply h g hg O κ C ε ε' hO hP
  rw [hO.step.1, hEq]
  exact hBound

end SigmaModel.FormalContraction

