module

public import YMFlow.Lib.Graphs.RAA2

/-!
# YMFlow.Lib.Graphs.RAA3

Library subject `Graphs`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Graphs.KerAlg`
- `YMFlow.M3.Proofs.Graphs.Inverse`
- `YMFlow.M3.Proofs.Graphs.InverseT`
- `YMFlow.M3.Proofs.Graphs.InvLoc`
- `YMFlow.M3.Proofs.Graphs.CondOn`
- `YMFlow.M3.Proofs.Graphs.PairD`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Graphs.KerAlg`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

/-- The basis vectors of the coordinate space. -/
noncomputable def bs (β : LieIdx N) : CV N := EuclideanSpace.single β 1

theorem sum_coord {ι : Type} (s : Finset ι) (f : ι → CV N) (α : LieIdx N) : (∑ i ∈ s, f i) α = ∑ i ∈ s, f i α :=
  map_sum (coC α) f s

theorem bs_apply (β α : LieIdx N) : (bs β : CV N) α = if α = β then 1 else 0 := by
  simp [bs]

theorem norm_bs (β : LieIdx N) : ‖(bs β : CV N)‖ = 1 := by simp [bs]

theorem repC_inv (g : SU N) (w : CV N) (α : LieIdx N) : (repC N).Ad g⁻¹ w α = ∑ γ, adSUMat g γ α * w γ := by
  rw [repC_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← YMFlow.Lib.SUChart.adSUMat_transpose]; rfl

theorem repC_inv_mul (g : SU N) (w : CV N) : (repC N).Ad g⁻¹ ((repC N).Ad g w) = w := by
  rw [← mul_apply_eq_comp, ← (repC N).mul, inv_mul_cancel, (repC N).one]; rfl

theorem repC_mul_inv (g : SU N) (w : CV N) : (repC N).Ad g ((repC N).Ad g⁻¹ w) = w := by
  rw [← mul_apply_eq_comp, ← (repC N).mul, mul_inv_cancel, (repC N).one]; rfl

/-! ## Sums over labels at a given point -/

theorem hasSum_pt {S : Type} (p : S) (a : LieIdx N → ℝ) :
    HasSum (fun φ : S × LieIdx N => if p = φ.1 then a φ.2 else 0) (∑ β, a β) := by
  have h := hasSum_sum_of_ne_finset_zero (f := fun φ : S × LieIdx N => if p = φ.1 then a φ.2 else 0)
    (s := ({p} : Finset (S)) ×ˢ (Finset.univ : Finset (LieIdx N))) (L := .unconditional _) fun φ hφ => if_neg fun h => hφ (by
      rw [Finset.mem_product]; exact ⟨Finset.mem_singleton.2 h.symm, Finset.mem_univ _⟩)
  rw [Finset.sum_product, Finset.sum_singleton] at h
  simpa using h

omit [CommRing R] in
theorem hasSum_src (p : Pt R) (a : Link R × LieIdx N → ℝ) :
    HasSum (fun i : Link R × LieIdx N => if i.1.1 = p then a i else 0) (∑ μ, ∑ γ, a ((p, μ), γ)) := by
  have h := hasSum_sum_of_ne_finset_zero (f := fun i : Link R × LieIdx N => if i.1.1 = p then a i else 0)
    (s := (({p} : Finset (Pt R)) ×ˢ (Finset.univ : Finset Dir)) ×ˢ (Finset.univ : Finset (LieIdx N)))
    (L := .unconditional _) fun i hi => if_neg fun h => hi (by
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨⟨Finset.mem_singleton.2 h, Finset.mem_univ _⟩, Finset.mem_univ _⟩)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_singleton] at h
  simpa using h

theorem hasSum_tgt (p : Pt R) (a : Link R × LieIdx N → ℝ) :
    HasSum (fun i : Link R × LieIdx N => if i.1.tgt = p then a i else 0) (∑ μ, ∑ γ, a ((p - unit μ, μ), γ)) := by
  let E : Link R × LieIdx N ≃ Link R × LieIdx N :=
    { toFun := fun i => ((i.1.1 - unit i.1.2, i.1.2), i.2)
      invFun := fun i => ((i.1.1 + unit i.1.2, i.1.2), i.2)
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  have h := hasSum_src p fun i => a (E i)
  rw [← E.hasSum_iff]
  refine h.congr_fun ?_ |> fun h => h
  intro i
  have : (E i).1.tgt = i.1.1 := sub_add_cancel _ _
  simp only [Function.comp_apply, this]

/-! ## `𝒟` and `𝒟*` -/

/-- The sum over a row of `𝒟`. -/
theorem hasSum_D (U : Field R (SU N)) (e : Link R) (γ : LieIdx N) (v : Pt R → CV N) :
    HasSum (fun φ : Pt R × LieIdx N => gaugeDKer U 0 (e, γ) φ * v φ.1 φ.2)
      (((repC N).Ad (U e) (v e.tgt) - v e.1) γ) := by
  have h1 := hasSum_pt e.tgt fun β => adSUMat (U e) γ β * v e.tgt β
  have h2 := hasSum_pt e.1 fun β => (if γ = β then 1 else 0) * v e.1 β
  have h := h1.sub h2
  have e1 : ((repC N).Ad (U e) (v e.tgt) - v e.1) γ =
      ∑ β, adSUMat (U e) γ β * v e.tgt β - ∑ β, (if γ = β then 1 else 0) * v e.1 β := by
    rw [PiLp.sub_apply, repC_apply]; simp
  rw [e1]
  refine h.congr_fun fun φ => ?_
  rw [gaugeDKer_zero, sub_mul]
  congr 1
  · by_cases h : e.tgt = φ.1 <;> simp [h]
  · by_cases h : e.1 = φ.1 <;> simp [h]

/-- The sum over a column of `𝒟`. -/
theorem hasSum_Dstar (U : Field R (SU N)) (x : Pt R) (α : LieIdx N) (w : Link R × LieIdx N → ℝ) :
    HasSum (fun i : Link R × LieIdx N => gaugeDKer U 0 i (x, α) * w i)
      (∑ μ, (∑ γ, adSUMat (U (x - unit μ, μ)) γ α * w ((x - unit μ, μ), γ) - w ((x, μ), α))) := by
  have h1 := hasSum_tgt x fun i => adSUMat (U i.1) i.2 α * w i
  have h2 := hasSum_src x fun i => (if i.2 = α then 1 else 0) * w i
  have h := h1.sub h2
  have e1 : ∑ μ, (∑ γ, adSUMat (U (x - unit μ, μ)) γ α * w ((x - unit μ, μ), γ) - w ((x, μ), α)) =
      ∑ μ, ∑ γ, adSUMat (U (x - unit μ, μ)) γ α * w ((x - unit μ, μ), γ) -
        ∑ μ, ∑ γ, (if γ = α then 1 else 0) * w ((x, μ), γ) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e1]
  refine h.congr_fun fun i => ?_
  rw [gaugeDKer_zero, sub_mul]
  congr 1
  · by_cases h : i.1.tgt = x <;> simp [h]
  · by_cases h : i.1.1 = x <;> simp [h]

/-- `𝒟*𝒟` on functions. -/
noncomputable def DDf (U : Field R (SU N)) (v : Pt R → CV N) (x : Pt R) : CV N :=
  (8 : ℝ) • v x - ∑ μ, ((repC N).Ad (U (x, μ)) (v (x + unit μ)) + (repC N).Ad (U (x - unit μ, μ))⁻¹ (v (x - unit μ)))

theorem DDf_eq (U : Field R (SU N)) (v : Pt R → CV N) (x : Pt R) (α : LieIdx N) :
    ∑ μ, (∑ γ, adSUMat (U (x - unit μ, μ)) γ α *
        ((repC N).Ad (U (x - unit μ, μ)) (v (Link.tgt (x - unit μ, μ))) - v (x - unit μ)) γ -
      ((repC N).Ad (U (x, μ)) (v (Link.tgt (x, μ))) - v x) α) = DDf U v x α := by
  have h : ∀ μ, ∑ γ, adSUMat (U (x - unit μ, μ)) γ α *
        ((repC N).Ad (U (x - unit μ, μ)) (v (Link.tgt (x - unit μ, μ))) - v (x - unit μ)) γ -
      ((repC N).Ad (U (x, μ)) (v (Link.tgt (x, μ))) - v x) α =
      (((2 : ℝ) • v x - ((repC N).Ad (U (x, μ)) (v (x + unit μ)) +
        (repC N).Ad (U (x - unit μ, μ))⁻¹ (v (x - unit μ)))) : CV N) α := by
    intro μ
    rw [← repC_inv, map_sub, repC_inv_mul, show Link.tgt ((x - unit μ, μ) : Link R) = x from sub_add_cancel _ _,
      show Link.tgt ((x, μ) : Link R) = x + unit μ from rfl]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun μ _ => h μ]
  unfold DDf
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sum_coord, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, show Fintype.card Dir = 4 from rfl, nsmul_eq_mul]
  push_cast
  ring

/-- The kernel of `𝒟*𝒟` on the point labels. -/
noncomputable def DDk (U : Field R (SU N)) (τ φ : Pt R × LieIdx N) : ℝ :=
  ∑' i : Link R × LieIdx N, gaugeDKer U 0 i τ * gaugeDKer U 0 i φ

theorem hasSum_DDk (U : Field R (SU N)) (x : Pt R) (α : LieIdx N) (v : Pt R → CV N) :
    HasSum (fun φ : Pt R × LieIdx N => DDk U (x, α) φ * v φ.1 φ.2) (DDf U v x α) := by
  have h : ∀ φ : Pt R × LieIdx N, DDk U (x, α) φ * v φ.1 φ.2 =
      ∑ μ, (∑ γ, adSUMat (U (x - unit μ, μ)) γ α * (gaugeDKer U 0 ((x - unit μ, μ), γ) φ * v φ.1 φ.2) -
        gaugeDKer U 0 ((x, μ), α) φ * v φ.1 φ.2) := by
    intro φ
    unfold DDk
    rw [(hasSum_Dstar U x α fun i => gaugeDKer U 0 i φ).tsum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [sub_mul, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [h]
  rw [← DDf_eq]
  exact hasSum_sum fun μ _ => (hasSum_sum fun γ _ => (hasSum_D U _ γ v).mul_left _).sub (hasSum_D U _ α v)

/-! ## Functionals of functions at a point -/

/-- The function with the value `v` at `y`, zero elsewhere. -/
noncomputable def ptX {V : Type} [NormedAddCommGroup V] (y : Pt R) (v : V) : XF R V := lp.single ∞ y v

omit [CommRing R] in
theorem ptX_apply {V : Type} [NormedAddCommGroup V] (y z : Pt R) (v : V) :
    (ptX y v : XF R V) z = if z = y then v else 0 := by
  unfold ptX; rw [lp.single_apply, Pi.single_apply]

omit [CommRing R] in
theorem norm_ptX {V : Type} [NormedAddCommGroup V] (y : Pt R) (v : V) : ‖(ptX y v : XF R V)‖ = ‖v‖ := by
  unfold ptX
  exact lp.norm_single (E := fun _ : Pt R => V) (p := ∞) ENNReal.zero_lt_top y v

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Inverse`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

section General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CommRing R] in
theorem ptX_smul (y : Pt R) (r : ℝ) (v : V) : (ptX y (r • v) : XF R V) = r • ptX y v := by
  unfold ptX; exact lp.single_smul (E := fun _ : Pt R => V) ∞ y r v

omit [CommRing R] in
theorem expMul_coe_zero (U : Field R (SU N)) : expMul (fun e => (0 : AF R N) e) U = U := by
  funext e
  show expSU 0 * U e = U e
  rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]

variable [Nontrivial V] [CompleteSpace V]

theorem TA_zero_apply (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (φ : XF R V) (x : Pt R) :
    TA W ρ U 0 φ x = stepF W ρ U φ x := by
  rw [TA_apply, expMul_coe_zero]

theorem RA_left (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (φ : XF R V) (x : Pt R) :
    RA W ρ U 0 φ x = φ x + stepF W ρ U (RA W ρ U 0 φ) x := by
  conv_lhs => rw [RA_eq_left]
  rw [← TA_zero_apply]
  rfl

end General

variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-! ## The orthogonal gauge -/

/-- The internal part of `(h/8)φ`. -/
noncomputable def Cel.cut (φ : Pt R → CV N) (z : Pt R) : CV N := if coarse z then 0 else (c.h z / 8) • φ z

theorem Cel.stepO_conj (U : Field R (SU N)) (φ : Pt R → CV N) {x : Pt R} (hx : ¬ coarse x) :
    DDf U (c.cut φ) x = c.h x • (φ x - stepF c.walkO (repC N) U φ x) := by
  have hh := c.h_pos x
  have key : ∀ (y : Pt R) (g : SU N), c.h x • (c.wt x y • (repC N).Ad g (φ y)) = (repC N).Ad g (c.cut φ y) := by
    intro y g
    unfold Cel.wt Cel.cut
    by_cases hy : coarse y
    · simp [hy]
    · rw [if_pos ⟨hx, hy⟩, if_neg hy, map_smul, smul_smul]
      congr 1
      field_simp
  unfold DDf stepF
  rw [smul_sub, Finset.smul_sum]
  congr 1
  · rw [Cel.cut, if_neg hx, smul_smul]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_add]
    exact (congrArg₂ (· + ·) (key _ _) (key _ _)).symm

variable [Nontrivial (CV N)]

/-- The kernel of `(𝔨_U𝒟_U(0))⁻¹` for the orthogonal gauge. -/
noncomputable def Cel.invO (U : Field R (SU N)) (φ τ : Pt R × LieIdx N) : ℝ :=
  c.h φ.1 / 8 * coC φ.2 (RA c.walkO (repC N) U 0 (ptX τ.1 ((c.h τ.1)⁻¹ • bs τ.2)) φ.1)

theorem Cel.invO_right (U : Field R (SU N)) (τ τ' : Pt R × LieIdx N) (hτ : ¬ coarse τ.1) :
    HasSum (fun φ : Pt R × LieIdx N => if coarse φ.1 then 0 else DDk U τ φ * c.invO U φ τ') (if τ = τ' then 1 else 0) := by
  obtain ⟨x, α⟩ := τ
  obtain ⟨y, β⟩ := τ'
  set s : XF R (CV N) := ptX y ((c.h y)⁻¹ • bs β) with hs
  have h := hasSum_DDk U x α (c.cut (RA c.walkO (repC N) U 0 s))
  rw [c.stepO_conj U _ hτ] at h
  have e1 : RA c.walkO (repC N) U 0 s x - stepF c.walkO (repC N) U (RA c.walkO (repC N) U 0 s) x = s x := by
    conv_lhs => rw [RA_left]
    rw [add_sub_cancel_right]
  rw [e1] at h
  have e2 : (c.h x • s x) α = if ((x, α) : Pt R × LieIdx N) = (y, β) then 1 else 0 := by
    rw [hs, ptX_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, smul_smul, mul_inv_cancel₀ (c.h_pos x).ne', one_smul, bs_apply]
      simp
    · rw [if_neg hxy, smul_zero, if_neg fun h => hxy (Prod.ext_iff.1 h).1]; rfl
  rw [e2] at h
  refine h.congr_fun fun φ => ?_
  unfold Cel.cut Cel.invO
  split_ifs with hc
  · exact (mul_zero _).symm
  · rfl

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.InverseT`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]
variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-- The weight function of the tree gauge. -/
noncomputable def Cel.g (x : Pt R) : ℝ := 2 ^ c.d x

theorem Cel.g_pos (x : Pt R) : 0 < c.g x := by unfold Cel.g; positivity

theorem Cel.g_ge (x : Pt R) : 1 ≤ c.g x := one_le_pow₀ (by norm_num)

theorem Cel.g_le (x : Pt R) : c.g x ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (c.le x)

theorem Cel.g_tree {x : Pt R} {i : Dir} (h : tree (x, i)) : c.g (x + unit i) = 2 * c.g x := by
  unfold Cel.g; rw [c.dep x i h, pow_succ, mul_comm]

theorem Cel.stepT_eq (U : Field R (SU N)) (φ : Pt R → CV N) (x : Pt R) :
    stepF c.walkT (repC N) U φ x =
      ∑ μ, if tree (x - unit μ, μ) then (1 / 2 : ℝ) • (repC N).Ad (U (x - unit μ, μ))⁻¹ (φ (x - unit μ)) else 0 := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  show (0 : ℝ) • _ + (if tree (x - unit μ, μ) then (1 / 2 : ℝ) else 0) • _ = _
  rw [zero_smul, zero_add, ite_smul, zero_smul]

theorem Cel.stepT_coarse (U : Field R (SU N)) (φ : Pt R → CV N) {x : Pt R} (hx : coarse x) :
    stepF c.walkT (repC N) U φ x = 0 := by
  rw [c.stepT_eq]
  refine Finset.sum_eq_zero fun μ _ => if_neg fun h => c.tgt _ _ h ?_
  rwa [sub_add_cancel]

theorem Cel.stepT_tree (U : Field R (SU N)) (φ : Pt R → CV N) {x : Pt R} {i : Dir} (h : tree (x, i)) :
    stepF c.walkT (repC N) U φ (x + unit i) = (1 / 2 : ℝ) • (repC N).Ad (U (x, i))⁻¹ (φ x) := by
  rw [c.stepT_eq, Finset.sum_eq_single i]
  · rw [add_sub_cancel_right, if_pos h]
  · intro μ _ hμ
    refine if_neg fun h' => hμ ?_
    exact (c.par _ (c.tgt _ _ h)).unique h' (by rwa [add_sub_cancel_right])
  · exact fun h => absurd (Finset.mem_univ i) h

variable [Nontrivial (CV N)]

/-- The source of the label `(e,γ)` of the tree gauge. -/
noncomputable def Cel.srcT (U : Field R (SU N)) (τ : Link R × LieIdx N) : XF R (CV N) :=
  ptX τ.1.tgt ((c.g τ.1.tgt)⁻¹ • (repC N).Ad (U τ.1)⁻¹ (bs τ.2))

/-- The kernel of `(𝔨_U𝒟_U(0))⁻¹` for the tree gauge. -/
noncomputable def Cel.invT (U : Field R (SU N)) (φ : Pt R × LieIdx N) (τ : Link R × LieIdx N) : ℝ :=
  c.g φ.1 * coC φ.2 (RA c.walkT (repC N) U 0 (c.srcT U τ) φ.1)

theorem Cel.invT_right (U : Field R (SU N)) (τ τ' : Link R × LieIdx N) (hτ : tree τ.1) (hτ' : tree τ'.1) :
    HasSum (fun φ : Pt R × LieIdx N => if coarse φ.1 then 0 else gaugeDKer U 0 τ φ * c.invT U φ τ')
      (if τ = τ' then 1 else 0) := by
  obtain ⟨⟨x, i⟩, α⟩ := τ
  set s : XF R (CV N) := c.srcT U τ' with hs
  set r : XF R (CV N) := RA c.walkT (repC N) U 0 s with hr
  have hy : ¬ coarse τ'.1.tgt := c.tgt _ _ hτ'
  have hx : ¬ coarse (x + unit i) := c.tgt _ _ hτ
  have hs0 : ∀ z, s z = if z = τ'.1.tgt then (c.g τ'.1.tgt)⁻¹ • (repC N).Ad (U τ'.1)⁻¹ (bs τ'.2) else 0 :=
    fun z => ptX_apply _ _ _
  have hrc : ∀ z, coarse z → r z = 0 := fun z hz => by
    rw [hr, RA_left, c.stepT_coarse U _ hz, hs0, if_neg fun h : z = τ'.1.tgt => hy (h ▸ hz), add_zero]
  have hrt : r (x + unit i) = s (x + unit i) + (1 / 2 : ℝ) • (repC N).Ad (U (x, i))⁻¹ (r x) := by
    conv_lhs => rw [hr, RA_left]
    rw [c.stepT_tree U _ hτ]
  have h := hasSum_D U (x, i) α fun z => if coarse z then 0 else c.g z • r z
  have e1 : (if coarse x then 0 else c.g x • r x) = c.g x • r x := by
    split_ifs with hc
    · rw [hrc x hc, smul_zero]
    · rfl
  have e2 : (repC N).Ad (U (x, i)) (if coarse (Link.tgt (x, i)) then 0 else c.g (Link.tgt (x, i)) • r (Link.tgt (x, i))) -
      (if coarse x then 0 else c.g x • r x) = c.g (x + unit i) • (repC N).Ad (U (x, i)) (s (x + unit i)) := by
    rw [e1, show Link.tgt ((x, i) : Link R) = x + unit i from rfl, if_neg hx, hrt, map_smul, map_add, map_smul,
      repC_mul_inv, smul_add, smul_smul, c.g_tree hτ, add_sub_assoc]
    rw [show 2 * c.g x * (1 / 2) = c.g x by ring, sub_self, add_zero]
  have e3 : (c.g (x + unit i) • (repC N).Ad (U (x, i)) (s (x + unit i))) α =
      if (((x, i), α) : Link R × LieIdx N) = τ' then 1 else 0 := by
    rw [hs0]
    by_cases hxy : x + unit i = τ'.1.tgt
    · obtain ⟨⟨x', i'⟩, β⟩ := τ'
      have hii : i = i' := (c.par _ hx).unique (by rwa [add_sub_cancel_right]) (by
        rw [hxy]
        show tree (x' + unit i' - unit i', i')
        rwa [add_sub_cancel_right])
      subst hii
      have hxx : x = x' := add_right_cancel hxy
      subst hxx
      rw [if_pos hxy, map_smul, repC_mul_inv, smul_smul]
      rw [show Link.tgt ((x, i) : Link R) = x + unit i from rfl, mul_inv_cancel₀ (c.g_pos _).ne', one_smul, bs_apply]
      simp
    · rw [if_neg hxy, map_zero, smul_zero, if_neg fun h => hxy (by rw [← h]; rfl)]; rfl
  rw [e2, e3] at h
  refine h.congr_fun fun φ => ?_
  by_cases hc : coarse φ.1
  · rw [if_pos hc, if_pos hc]; exact (mul_zero _).symm
  · rw [if_neg hc, if_neg hc]; rfl

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.InvLoc`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

section General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `A ↦ ad A_e`. -/
noncomputable def adE (ρ : Rep N V) (e : Link R) : AF R N →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun A => ρ.ad (A e)
      map_add' := fun A B => by simp
      map_smul' := fun r A => by simp } ‖ρ.ad‖
    fun A => (ρ.ad.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_infNorm A e) ρ.ad.opNorm_nonneg)

omit [CommRing R] in
theorem norm_adE_le (ρ : Rep N V) (e : Link R) : ‖(adE ρ e : AF R N →L[ℝ] (V →L[ℝ] V))‖ ≤ ‖ρ.ad‖ :=
  LinearMap.mkContinuous_norm_le _ ρ.ad.opNorm_nonneg _

omit [CommRing R] in
theorem exp_neg_adE (ρ : Rep N V) (e : Link R) (A : AF R N) :
    NormedSpace.exp ((-adE ρ e) A) = ρ.Ad (expSU (A e))⁻¹ := by
  rw [← YMFlow.Lib.SUChart.expSU_neg, ← ρ.exp_ad, map_neg]
  rfl

variable [Nontrivial V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Nontrivial V] in
theorem contDiff_expcomp (L : (V →L[ℝ] V) →L[ℝ] W) (l : E →L[ℝ] (V →L[ℝ] V)) :
    ContDiff ℝ ω fun A => L (NormedSpace.exp (l A)) :=
  L.contDiff.comp (contDiff_expA.comp l.contDiff)

theorem norm_iter_expcomp_le (L : (V →L[ℝ] V) →L[ℝ] W) (hL : ‖L‖ ≤ 1) (l : E →L[ℝ] (V →L[ℝ] V)) {a : ℝ}
    (hl : ‖l‖ ≤ a) (i : ℕ) : ‖iteratedFDeriv ℝ i (fun A => L (NormedSpace.exp (l A))) 0‖ ≤ (1 + a) ^ i := by
  have h1 : (fun A => L (NormedSpace.exp (l A))) = L ∘ ((NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) ∘ l) := rfl
  have hc : ContDiff ℝ ω ((NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) ∘ l) := contDiff_expA.comp l.contDiff
  rw [h1, L.iteratedFDeriv_comp_left hc.contDiffAt le_top, l.iteratedFDeriv_comp_right contDiff_expA _ le_top, map_zero]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_left (pow_nonneg l.opNorm_nonneg _) (norm_iter_exp_le i)).trans ?_
  exact pow_le_pow_left₀ l.opNorm_nonneg (hl.trans (by linarith)) i

theorem RA_expMul (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) :
    RA W ρ (expMul (fun e => A e) U) 0 = RA W ρ U A := by
  unfold RA
  congr 2
  apply ContinuousLinearMap.ext
  intro φ
  apply lp.ext
  funext x
  rw [TA_zero_apply, TA_apply]

end General

variable [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]
variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-! ## The kernel of `𝒟` -/

/-- The constants of the kernel of `𝒟`. -/
noncomputable def kM (N : ℕ) (l : ℕ) : ℝ := (1 + ‖(repC N).ad‖) ^ l + 1

variable [Nontrivial (CV N)]

/-! ## The inverses -/

/-- The constants of the inverse of the orthogonal gauge. -/
noncomputable def oM (N D : ℕ) (l : ℕ) : ℝ :=
  walkM (rateO D) (8 / rateO D * (1 + ‖(repC N).ad‖)) 1 (fun _ => 1) l

omit [Nontrivial (CV N)] in
theorem src_invO (τ : Pt R × LieIdx N) :
    Src (fun _ => 1) τ.1 fun _ : AF R N => (ptX τ.1 ((c.h τ.1)⁻¹ • bs τ.2) : XF R (CV N)) := by
  have hg := c.h_pos τ.1
  refine ⟨contDiff_const, fun _ z hz => ?_, fun _ _ _ => rfl, fun i => ?_⟩
  · rw [ptX_apply, if_neg fun h => ?_]
    rw [h, YMFlow.Lib.Poly.pdist_self'] at hz; omega
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [norm_iteratedFDeriv_zero, norm_ptX, norm_smul, norm_bs, mul_one, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (c.h_ge _)
    · rw [iteratedFDeriv_const_of_ne hi.ne']; simp

theorem loc_invO (h1 : CoordAbs.cabs (1 : R) ≤ 1) (U : Field R (SU N)) (φ τ : Pt R × LieIdx N) :
    Loc (rateO D) (oM N D) φ.1 τ.1 fun A : AF R N => c.invO (expMul (fun e => A e) U) φ τ := by
  have hξ := src_invO (N := N) c τ
  have hu : ‖((c.h φ.1 / 8) • coC φ.2 : CV N →L[ℝ] ℝ)‖ ≤ 1 := by
    have h2 := c.h_pos φ.1
    have h3 := c.h_le φ.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) (norm_coC_le _)
  have h := walk_loc h1 c.walkO (repC N) U hξ _ hu φ.1
  simp only [Cel.invO, RA_expMul]
  exact h

/-- The constants of the inverse of the tree gauge. -/
noncomputable def tM (N D : ℕ) (l : ℕ) : ℝ :=
  walkM (1 / 2) (8 / (1 / 2) * (1 + ‖(repC N).ad‖)) (2 ^ D) (fun i => (1 + ‖(repC N).ad‖) ^ i) l

theorem src_invT (h1 : CoordAbs.cabs (1 : R) ≤ 1) (U : Field R (SU N)) (τ : Link R × LieIdx N) :
    Src (fun i => (1 + ‖(repC N).ad‖) ^ i) τ.1.1 fun A : AF R N => c.srcT (expMul (fun e => A e) U) τ := by
  obtain ⟨e, γ⟩ := τ
  have hg := c.g_pos e.tgt
  let Λ : CV N →L[ℝ] XF R (CV N) := LinearMap.mkContinuous
    { toFun := fun v => ptX e.tgt v
      map_add' := fun v w => lp.single_add (E := fun _ : Pt R => CV N) ∞ e.tgt v w
      map_smul' := fun r v => ptX_smul e.tgt r v } 1 fun v => by rw [one_mul]; exact (norm_ptX e.tgt v).le
  have hΛ : ‖Λ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let L : (CV N →L[ℝ] CV N) →L[ℝ] XF R (CV N) :=
    (Λ.comp ((c.g e.tgt)⁻¹ • (repC N).Ad (U e)⁻¹)).comp (ContinuousLinearMap.apply ℝ (CV N) (bs γ))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    show ‖(ptX e.tgt ((c.g e.tgt)⁻¹ • (repC N).Ad (U e)⁻¹ (T (bs γ))) : XF R (CV N))‖ ≤ _
    rw [norm_ptX, norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
    have h2 : ‖(repC N).Ad (U e)⁻¹ (T (bs γ))‖ ≤ ‖T‖ := by
      refine (((repC N).Ad (U e)⁻¹).le_of_opNorm_le ((repC N).norm_le _) _).trans ?_
      rw [one_mul]
      refine (T.le_opNorm _).trans ?_
      rw [norm_bs, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (c.g_ge _))).trans h2
  have hf : ∀ A : AF R N, c.srcT (expMul (fun e => A e) U) (e, γ) = L (NormedSpace.exp ((-adE (repC N) e) A)) := by
    intro A
    show (ptX e.tgt ((c.g e.tgt)⁻¹ • (repC N).Ad (expSU (A e) * U e)⁻¹ (bs γ)) : XF R (CV N)) =
      ptX e.tgt ((c.g e.tgt)⁻¹ • (repC N).Ad (U e)⁻¹ (NormedSpace.exp ((-adE (repC N) e) A) (bs γ)))
    rw [exp_neg_adE, mul_inv_rev, (repC N).mul]
    rfl
  refine ⟨?_, fun A z hz => ?_, fun A A' hA => ?_, fun i => ?_⟩
  · simp only [hf]
    exact contDiff_expcomp L _
  · show (ptX e.tgt _ : XF R (CV N)) z = 0
    rw [ptX_apply, if_neg fun h => ?_]
    have := pdist_add_unit_le h1 e.1 e.2
    rw [h, YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps] at hz
    exact absurd this (not_le.2 hz)
  · simp only [Cel.srcT, expMul, hA e rfl]
  · simp only [hf]
    refine norm_iter_expcomp_le L hL _ ?_ i
    exact (ContinuousLinearMap.opNorm_neg _).le.trans (norm_adE_le _ _)

theorem loc_invT (h1 : CoordAbs.cabs (1 : R) ≤ 1) (U : Field R (SU N)) (φ : Pt R × LieIdx N) (τ : Link R × LieIdx N) :
    Loc (1 / 2) (tM N D) φ.1 τ.1.1 fun A : AF R N => c.invT (expMul (fun e => A e) U) φ τ := by
  have hξ := src_invT c h1 U τ
  have hu : ‖(c.g φ.1 • coC φ.2 : CV N →L[ℝ] ℝ)‖ ≤ 2 ^ D := by
    rw [norm_smul, Real.norm_of_nonneg (c.g_pos _).le]
    exact (mul_le_of_le_one_right (c.g_pos _).le (norm_coC_le _)).trans (c.g_le _)
  have h := walk_loc h1 c.walkT (repC N) U hξ _ hu φ.1
  simp only [Cel.invT, RA_expMul]
  exact h

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.CondOn`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]

theorem oM_nonneg (N D l : ℕ) : 0 ≤ oM N D l := by
  have := (repC N).ad.opNorm_nonneg
  have hq := rateO_pos D
  exact walkM_nonneg hq.le (rateO_lt D) (by positivity) zero_le_one (fun _ => zero_le_one) l

theorem tM_nonneg (N D l : ℕ) : 0 ≤ tM N D l := by
  have := (repC N).ad.opNorm_nonneg
  exact walkM_nonneg (by norm_num) (by norm_num) (by positivity) (by positivity) (fun _ => by positivity) l

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.PairD`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ}

/-- The field labels. -/
def Fw (N : ℕ) : WTy := ⟨FLab N, wS linkSites, isWt_link.one_le, isWt_link.summ⟩

/-- The gauge labels. -/
def Gw (N : ℕ) : WTy := ⟨GLab N, wS ptSites, isWt_pt.one_le, isWt_pt.summ⟩

/-! ## Locality from the decay in the distance of the points -/

theorem enorm4_ptR_sub (x y : Pt ℤ) : enorm4 (ptR x - ptR y) ≤ 4 * (pdist x y : ℝ) := by
  refine (enorm4_le_sum_abs _).trans ?_
  have h : ∀ k : Dir, |(ptR x - ptR y) k| ≤ (pdist x y : ℝ) := fun k => by
    have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist x y k
    have h2 : |(ptR x - ptR y) k| = ((x k - y k).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]; rfl
    rw [h2]; exact_mod_cast h1
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_
  simp

/-- Exponential decay in the distance of the points gives locality. -/
theorem ll_of_pd {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} (x : S → Pt ℤ) (x' : S' → Pt ℤ)
    (hx : ∀ s, enorm4 (dS.pos s - ptR (x s)) ≤ 1) (hx' : ∀ s, enorm4 (dS'.pos s - ptR (x' s)) ≤ 1)
    {A : S × LieIdx N → S' × LieIdx N → T3} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ p q, n3 (A p q) ≤ C * Real.exp (-(c * (pdist (x p.1) (x' q.1) : ℝ)))) :
    LL (wS dS) (wS dS') A := by
  refine ll_of_dist (m := 0) fun k => ?_
  obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc k
  refine ⟨C * (4 ^ k * B), by positivity, fun p q => ?_⟩
  set r : ℝ := (pdist (x p.1) (x' q.1) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hd : dd (dS.pos p.1) (dS'.pos q.1) ≤ 4 * (1 + r) := by
    have e : dS.pos p.1 - dS'.pos q.1 = (dS.pos p.1 - ptR (x p.1)) + ((ptR (x p.1) - ptR (x' q.1)) +
        -(dS'.pos q.1 - ptR (x' q.1))) := by abel
    have a1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos p.1 - ptR (x p.1)) ((ptR (x p.1) - ptR (x' q.1)) +
        -(dS'.pos q.1 - ptR (x' q.1)))
    have a2 := YMFlow.Lib.Taylor.enorm4_add_le (ptR (x p.1) - ptR (x' q.1)) (-(dS'.pos q.1 - ptR (x' q.1)))
    rw [YMFlow.Lib.Taylor.enorm4_neg] at a2
    have a3 := enorm4_ptR_sub (x p.1) (x' q.1)
    unfold dd
    rw [e]
    linarith [hx p.1, hx' q.1]
  have hd1 := one_le_dd (dS.pos p.1) (dS'.pos q.1)
  rw [pow_zero, mul_one]
  calc n3 (A p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ k ≤
      (C * Real.exp (-(c * r))) * (4 * (1 + r)) ^ k :=
        mul_le_mul (h p q) (pow_le_pow_left₀ (by linarith) hd k) (by positivity) (by positivity)
    _ ≤ (C * Real.exp (-(c * r))) * (4 ^ k * (B * Real.exp (c * r))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 r hr) (by positivity)) (by positivity)
    _ = C * (4 ^ k * B) * (Real.exp (-(c * r)) * Real.exp (c * r)) := by ring
    _ = C * (4 ^ k * B) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem link_near (e : Link ℤ) : enorm4 (linkSites.pos e - ptR e.1) ≤ 1 := by
  show enorm4 (midpt e - ptR e.1) ≤ 1
  rw [show midpt e - ptR e.1 = (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) from add_sub_cancel_left _ _]
  exact enorm4_half e.2

theorem pt_near (x : Pt ℤ) : enorm4 (ptSites.pos x - ptR x) ≤ 1 := by
  show enorm4 (ptR x - ptR x) ≤ 1
  rw [sub_self]
  simp [enorm4, esq]

theorem tgt_sub_midpt (e : Link ℤ) : ptR e.tgt - midpt e = (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
  funext i
  simp only [ptR, midpt, Link.tgt, unit, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  by_cases hi : i = e.2
  · subst hi; simp; norm_num
  · simp [hi]

/-! ## `𝒟` -/

/-- The coefficients of `𝒟` grow at most quadratically. -/
theorem n3_D_le (X : Lie N) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    n3 (T3.mk fun n => Dker0 X n e x α β) ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * 4 * wS linkSites (e, α) ^ 2 := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hw := wS_one_le linkSites (e, α)
  by_cases h : e.1 = x ∨ e.tgt = x
  · set k : ℝ := ((x 1 : ℝ) - midpt e 1) * midpt e 0
    have e1 : (T3.mk fun n => Dker0 X n e x α β) =
        YMFlow.Lib.Taylor.sg e x • tT fun t => YMFlow.Lib.SUChart.ex (adMat X) (k * t) α β := by
      refine T3.ext fun n => ?_
      rw [T3.mk_apply, T3.smul_apply, tT_apply, YMFlow.Lib.Taylor.Dker0_eq]
      unfold YMFlow.Lib.Taylor.tcM
      rw [← YMFlow.Lib.Taylor.taylorCoeff_const_mul]
      refine congrArg _ (funext fun t => ?_)
      exact congrFun (congrFun (YMFlow.Lib.Taylor.Dm_sg X t e x) α) β
    have hs : |YMFlow.Lib.Taylor.sg e x| ≤ 1 := by
      unfold YMFlow.Lib.Taylor.sg
      split_ifs <;> norm_num
    have hk : 1 + |k| ≤ 2 * wS linkSites (e, α) := by
      have a1 : |(x 1 : ℝ) - midpt e 1| ≤ 1 := by
        have : ∀ y : Pt ℤ, enorm4 (ptR y - midpt e) ≤ 1 → |(y 1 : ℝ) - midpt e 1| ≤ 1 := fun y hy =>
          (YMFlow.Lib.Misc.abs_le_enorm4 (ptR y - midpt e) 1).trans hy
        rcases h with h | h
        · refine this x ?_
          rw [← h, ← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]; exact link_near e
        · refine this x ?_
          rw [← h, tgt_sub_midpt]; exact enorm4_half e.2
      have a2 := YMFlow.Lib.Misc.abs_le_enorm4 (midpt e) 0
      have a3 : |k| ≤ enorm4 (midpt e) := by
        simp only [k]
        rw [abs_mul]
        calc _ ≤ 1 * enorm4 (midpt e) := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have a4 : wS linkSites (e, α) = 1 + enorm4 (midpt e) := rfl
      linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
    rw [e1]
    refine (n3_smul_le hs _).trans ((n3_tT_ex _ k α β).trans ?_)
    have h3 := pow_le_pow_left₀ (by positivity) hk 2
    calc 3 * (1 + |k|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) ≤
        3 * (2 * wS linkSites (e, α)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
      _ = _ := by ring
  · push Not at h
    have e1 : (T3.mk fun n => Dker0 X n e x α β) = 0 := T3.ext fun n => by
      rw [T3.mk_apply, YMFlow.Lib.SUChart.Dker0_eq_zero X n e h.1 h.2]; rfl
    rw [e1, n3_zero]; positivity

/-! ## Projections on labels -/

/-- The projection on the labels with the property `p`. -/
def pr (A : WTy) (p : A.ι → Prop) : A ⟶ A :=
  ⟨fun a b => if a = b ∧ p a then 1 else 0, by
    have h : ∀ a b : A.ι, n3 (if a = b ∧ p a then (1 : T3) else 0) ≤ n3 (I3 a b : T3) := fun a b => by
      unfold I3
      by_cases h1 : a = b
      · by_cases h2 : p a
        · rw [if_pos ⟨h1, h2⟩, if_pos h1]
        · rw [if_neg fun h => h2 h.2, n3_zero]; exact n3_nonneg _
      · rw [if_neg fun h => h1 h.1, if_neg h1]
    refine ⟨fun K => ?_, fun K => ?_⟩
    · obtain ⟨m, C, hC, h1⟩ := gd_I3 A.h K
      exact ⟨m, C, hC, fun a b => (mul_le_mul_of_nonneg_right (h a b) (A.h.pow_pos b K).le).trans (h1 a b)⟩
    · obtain ⟨m, C, hC, h1⟩ := gd_I3 A.h K
      refine ⟨m, C, hC, fun b a => (mul_le_mul_of_nonneg_right (h a b) (A.h.pow_pos a K).le).trans ?_⟩
      have := h1 b a
      rwa [show (I3 b a : T3) = I3 a b from congrFun (congrFun tp_I3 a) b] at this⟩

theorem pr_m (A : WTy) (p : A.ι → Prop) (a b : A.ι) : (pr A p).m a b = if a = b ∧ p a then 1 else 0 := rfl

theorem pr_comp {A B : WTy} (p : A.ι → Prop) (f : A ⟶ B) (a : A.ι) (c : B.ι) :
    (pr A p ≫ f).m a c = if p a then f.m a c else 0 := by
  rw [comp_m]
  show ∑' b, (pr A p).m a b * f.m b c = _
  rw [tsum_eq_single a fun b hb => by rw [pr_m, if_neg fun h => hb h.1.symm, zero_mul], pr_m]
  by_cases h : p a
  · rw [if_pos ⟨rfl, h⟩, if_pos h, one_mul]
  · rw [if_neg fun q => h q.2, if_neg h, zero_mul]

theorem tr'_pr (A : WTy) (p : A.ι → Prop) : tr' (pr A p) = pr A p := hom_ext (funext fun a => funext fun b => by
  show (pr A p).m b a = (pr A p).m a b
  rw [pr_m, pr_m]
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg fun q => h q.1.symm, if_neg fun q => h q.1])

theorem comp_pr {A B : WTy} (p : B.ι → Prop) (f : A ⟶ B) (a : A.ι) (c : B.ι) :
    (f ≫ pr B p).m a c = if p c then f.m a c else 0 := by
  have h := pr_comp p (tr' f) c a
  have e : f ≫ pr B p = tr' (pr B p ≫ tr' f) := by rw [tr'_comp, tr'_tr', tr'_pr]
  rw [e]; exact h

theorem pr_pr (A : WTy) (p : A.ι → Prop) : pr A p ≫ pr A p = pr A p := hom_ext (funext fun a => funext fun b => by
  rw [pr_comp, pr_m]
  by_cases h : p a
  · rw [if_pos h]
  · rw [if_neg h, if_neg fun q => h q.2])

theorem one_sub_pr (A : WTy) (p : A.ι → Prop) : 𝟙 A - pr A p = pr A fun a => ¬ p a :=
  hom_ext (funext fun a => funext fun b => by
    rw [sub_m]
    show (I3 a b : T3) - (pr A p).m a b = _
    rw [pr_m, pr_m, I3]
    by_cases h1 : a = b
    · subst h1
      by_cases h2 : p a <;> simp [h2]
    · simp [h1])

/-! ## The matrices -/

variable (b : ℕ) (X : Lie N)

/-- The identity on the internal functions. -/
def mJ (N b : ℕ) : Gw N ⟶ Gw N := pr (Gw N) fun φ => ¬ InCoarseZ b φ.1

/-- The projection on the links of the tree. -/
def mq (N b : ℕ) : Fw N ⟶ Fw N := pr (Fw N) fun i => inTree b i.1

/-- The projection on the free links. -/
def mf (N b : ℕ) : Fw N ⟶ Fw N := pr (Fw N) fun i => ¬ inTree b i.1

theorem one_sub_mf : 𝟙 (Fw N) - mf N b = mq N b := by
  rw [mf, one_sub_pr, mq]; simp only [not_not]

theorem ll_fineD : LL (wS linkSites) (wS ptSites) (tl (fineD b X).lab) := by
  refine ll_of_dist (m := 2) fun k => ?_
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat (fineX b X))
  refine ⟨3 * YMFlow.Lib.Taylor.cA (adMat (fineX b X)) * 4 * 2 ^ k, by positivity, fun p q => ?_⟩
  obtain ⟨e, α⟩ := p
  obtain ⟨x, β⟩ := q
  have hw := wS_one_le (N := N) linkSites (e, α)
  have hw' := wS_one_le (N := N) ptSites (x, β)
  have hd1 := one_le_dd (linkSites.pos e) (ptSites.pos x)
  by_cases h : ¬ InCoarseZ b x ∧ (e.1 = x ∨ e.tgt = x)
  · have e1 : tl (fineD b X).lab (e, α) (x, β) = T3.mk fun n => Dker0 (fineX b X) n e x α β := T3.ext fun n => by
      show (fineD b X) n e x α β = _
      rw [fineD, if_neg h.1]; rfl
    have hd : dd (linkSites.pos e) (ptSites.pos x) ≤ 2 := by
      show 1 + enorm4 (midpt e - ptR x) ≤ 2
      rcases h.2 with h | h
      · rw [← h]; have := link_near e; change enorm4 (midpt e - ptR e.1) ≤ 1 at this; linarith
      · rw [← h, ← YMFlow.Lib.Taylor.enorm4_neg, neg_sub, tgt_sub_midpt]
        linarith [enorm4_half e.2]
    rw [e1]
    refine (mul_le_mul (n3_D_le (fineX b X) e x α β) (pow_le_pow_left₀ (by linarith) hd k) (by positivity) (by positivity)).trans ?_
    have h3 : wS linkSites (e, α) ^ 2 ≤ (wS linkSites (e, α) * wS ptSites (x, β)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hw') 2
    calc _ = 3 * YMFlow.Lib.Taylor.cA (adMat (fineX b X)) * 4 * 2 ^ k * wS linkSites (e, α) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have e1 : tl (fineD b X).lab (e, α) (x, β) = 0 := T3.ext fun n => by
      show (fineD b X) n e x α β = 0
      rw [fineD]
      split_ifs with hx
      · rfl
      · have h' : ¬ (e.1 = x ∨ e.tgt = x) := fun q => h ⟨hx, q⟩
        push Not at h'
        rw [YMFlow.Lib.SUChart.Dker0_eq_zero (fineX b X) n e h'.1 h'.2]; rfl
    rw [e1, n3_zero, zero_mul]; positivity

/-- `𝒟` on the internal functions. -/
def mD : Fw N ⟶ Gw N := ⟨tl (fineD b X).lab, ll_fineD b X⟩

/-- `𝒟` at `t = 0`. -/
theorem mD_zero (i : FLab N) (φ : GLab N) :
    (mD b X).m i φ 0 = if InCoarseZ b φ.1 then 0 else gaugeDKer (1 : Field ℤ (SU N)) 0 i φ := by
  obtain ⟨e, α⟩ := i
  obtain ⟨x, β⟩ := φ
  show (fineD b X) 0 e x α β = _
  rw [fineD]
  split_ifs with hx
  · rfl
  · have e1 : Dker0 (fineX b X) 0 e x α β = YMFlow.Lib.Taylor.Dm (fineX b X) 0 e x α β := by
      rw [YMFlow.Lib.Taylor.Dker0_eq]
      show taylorCoeff 0 _ = _
      simp [taylorCoeff]
    rw [e1, YMFlow.Lib.Taylor.Dm_sg, mul_zero, YMFlow.Lib.SUChart.Ex_zero, gaugeDKer_zero, Matrix.smul_apply, Matrix.one_apply]
    unfold YMFlow.Lib.Taylor.sg
    simp only [Pi.one_apply, YMFlow.Lib.SUChart.adSUMat_one, Matrix.one_apply, smul_eq_mul, eq_comm (a := x)]
    by_cases h1 : e.tgt = x <;> by_cases h2 : e.1 = x <;> by_cases h3 : α = β <;> simp [h1, h2, h3]

theorem mD_J : mD b X ≫ mJ N b = mD b X := hom_ext (funext fun i => funext fun φ => by
  rw [mJ, comp_pr]
  by_cases h : InCoarseZ b φ.1
  · rw [if_neg (not_not.2 h)]
    refine T3.ext fun n => ?_
    show 0 = (fineD b X) n i.1 φ.1 i.2 φ.2
    rw [fineD, if_pos h]; rfl
  · rw [if_pos h])

end YMFlow.Lib.Graphs

end
