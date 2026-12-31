module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Site

/-! # PenaltyPairMoments: rescaling the mixed partials and summing their spatial weights,
P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open Compact Stiff ConditionalTaylor Set Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ}

@[expose] def word (marked : Bool) (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) : List (Label g d) :=
  (if marked then [Sum.inl none] else []) ++ J.map (Sum.inl ∘ some) ++ C.map Sum.inr

@[expose] def blocks (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) : List g.Y :=
  J.map Prod.fst ++ C.map (fun c => g.index c.1)

theorem word_len (marked : Bool) (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) :
    (word marked J C).length = (if marked then 1 else 0) + J.length + C.length := by
  cases marked <;> simp [word, Nat.add_comm, Nat.add_left_comm]

theorem word_jet (marked : Bool) (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) (F : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ) :
    euclidMixed F (word marked J C) =
      euclidJet F (if marked then none :: J.map some else J.map some) C := by
  cases marked <;> simp [word, euclidJet, List.map_map]

theorem mem_labelBlock (marked : Bool) (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) {y : g.Y} (hy : y ∈ blocks J C) (x : g.X) :
    ∃ i : Fin (word marked J C).length, labelBlock x ((word marked J C).get i) = y := by
  have h : y ∈ (word marked J C).map (labelBlock x) := by
    cases marked
    · simpa [word, blocks, List.map_map, Function.comp_def, labelBlock] using hy
    · simp only [word, ite_true, List.cons_append, List.nil_append, List.map_cons,
        List.mem_cons]
      exact Or.inr (by simpa [blocks, List.map_map, Function.comp_def, labelBlock] using hy)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
  exact ⟨i, rfl⟩

private theorem prod_mark (s : ℝ) (marked : Bool) (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) :
    ∏ i : Fin (word marked J C).length, markScale s ((word marked J C).get i) =
      if marked then s else 1 := by
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have h₁ : (J.map (markScale s ∘ Sum.inl ∘ some)).prod = 1 := by
    induction J <;> simp [*, Function.comp_def, markScale]
  have h₂ : (C.map (markScale s ∘ Sum.inr)).prod = 1 := by
    induction C <;> simp [*, Function.comp_def, markScale]
  cases marked <;> simp [word, List.map_map, markScale, h₁, h₂]

theorem mixed_iterated {U : Set (PairLabel g d → ℝ)}
    {F : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (ls : List (Label g d)) {θ : PairLabel g d → ℝ} (hθ : θ ∈ U)
    (z : EuclidCoords g.X d) :
    euclidMixed F ls θ z = iteratedFDeriv ℝ ls.length (Function.uncurry F) (θ,z)
      (fun i => EuclidRecursion.jetDirection (ls.get i)) := by
  have hh := EuclidRecursion.mixed_word hU hF ls (x := (θ,z)) ⟨hθ, trivial⟩
  have hs := hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds (show (θ,z) ∈ U ×ˢ univ
    from ⟨hθ, trivial⟩))
  have hmap : List.ofFn (fun i => EuclidRecursion.jetDirection (ls.get i)) =
      ls.map (EuclidRecursion.jetDirection (d := d)) := by
    change List.ofFn ((EuclidRecursion.jetDirection (d := d)) ∘ ls.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have ht := EuclidRecursion.directionWord_ofFn_at ls.length
    (fun i => EuclidRecursion.jetDirection (ls.get i)) (Function.uncurry F) (θ,z)
    (hs.of_le (by simp))
  rw [hmap] at ht
  exact hh.trans ht

namespace Endpoints

variable (A : Endpoints g d)

theorem site_mixed_bound {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H) (marked : Bool)
    (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d))
    (hm : 1 ≤ (word marked J C).length) (hm8 : (word marked J C).length ≤ 8)
    (x : g.X) (z : EuclidCoords g.X d) :
    let ls := word marked J C
    let Q := A.jets x z (S.U x ×ˢ univ) ((S.openU x).prod isOpen_univ) ⟨S.baseU x, trivial⟩ ls
    |euclidMixed (fun θ z => A.siteTerm N x (θ,z)) ls (pairPoint g d A.t) z| ≤
      H * (1+‖euclidSite z x‖)^n * A.wallValue N x z ^ 9 *
        Real.exp (-A.r * (Q.reach (g.index x) id + if marked then A.dist x else 0)) := by
  dsimp only
  let ls := word marked J C
  let Q := A.jets x z (S.U x ×ˢ univ) ((S.openU x).prod isOpen_univ) ⟨S.baseU x, trivial⟩ ls
  let f := A.siteTerm N x
  have he : Q.jet f (id : Fin ls.length → Fin ls.length) =
      (if marked then A.scale x else 1) *
        euclidMixed (fun θ z => f (θ,z)) ls (pairPoint g d A.t) z := by
    change iteratedFDeriv ℝ ls.length f (A.base z)
      (fun i => markScale (A.scale x) (ls.get i) • EuclidRecursion.jetDirection (ls.get i)) = _
    rw [ContinuousMultilinearMap.map_smul_univ, prod_mark]
    rw [mixed_iterated (F := fun θ z => f (θ,z)) (S.openU x) (S.smooth x) _ (S.baseU x)]
    rfl
  have h := S.bound x z ls _ hm hm8 id
  have he' := A.env_eq (x := x) (hU := (S.openU x).prod isOpen_univ)
    (hp := show A.base z ∈ S.U x ×ˢ univ from ⟨S.baseU x, trivial⟩)
    (ls := ls) id (H * (1+‖euclidSite z x‖)^n * A.wallValue N x z ^ 9) 0
  rw [he, he', Real.norm_eq_abs, abs_mul] at h
  have hpos : 0 < (if marked then A.scale x else 1) := by
    cases marked <;> simp [A.scale_pos]
  rw [abs_of_pos hpos] at h
  have h' : |euclidMixed (fun θ z => f (θ,z)) ls (pairPoint g d A.t) z| ≤
      H * (1+‖euclidSite z x‖)^n * A.wallValue N x z^9 *
        Real.exp (-A.r * Q.reach (g.index x) id) / (if marked then A.scale x else 1) :=
    (le_div_iff₀' hpos).mpr h
  refine h'.trans_eq ?_
  cases marked
  · simp only [Bool.false_eq_true, ite_false, div_one, add_zero]
    rfl
  · simp only [ite_true, scale]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    ring

theorem mixed_sum {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H)
    (hDt : A.D.tests.Valid) (ls : List (Label g d)) :
    euclidMixed (A.D.pairPenalty A.V₀ A.V₁ A.E₀ A.E₁ N) ls (pairPoint g d A.t) =
      fun z => ∑ x, euclidMixed (fun θ z => A.siteTerm N x (θ,z)) ls (pairPoint g d A.t) z := by
  let U := ⋂ x, S.U x
  have hU : IsOpen U := isOpen_iInter_of_finite S.openU
  have hp : pairPoint g d A.t ∈ U := mem_iInter.mpr S.baseU
  have hs : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (A.siteTerm N x) (U ×ˢ univ) :=
    fun x => (S.smooth x).mono fun _ h => ⟨mem_iInter.mp h.1 x, trivial⟩
  have he : EqOn (Function.uncurry (A.D.pairPenalty A.V₀ A.V₁ A.E₀ A.E₁ N))
      (fun p => ∑ x, A.siteTerm N x p) (U ×ˢ univ) := by
    intro p hp'
    refine A.site_eq_penalty N p hDt ?_ ?_
    · exact fun y => (S.nonzero (0,0) p.1 (mem_iInter.mp hp'.1 _) y).1
    · exact fun y => (S.nonzero (0,0) p.1 (mem_iInter.mp hp'.1 _) y).2
  have hF := (ContDiffOn.sum (fun x _ => hs x)).congr he
  funext z
  rw [mixed_iterated hU hF ls hp]
  have hmem : A.base z ∈ U ×ˢ univ := ⟨hp, trivial⟩
  have hcon := (he.eventuallyEq_of_mem ((hU.prod isOpen_univ).mem_nhds hmem)).iteratedFDeriv ℝ
    ls.length
  have hh := hcon.eq_of_nhds
  change iteratedFDeriv ℝ _ _ (pairPoint g d A.t, z) = _ at hh
  rw [hh]
  rw [iteratedFDeriv_fun_sum_apply (fun x _ =>
    ((hs x).contDiffAt ((hU.prod isOpen_univ).mem_nhds hmem)).of_le (by simp)), sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (mixed_iterated (F := fun θ z => A.siteTerm N x (θ,z)) hU (hs x) ls hp z).symm

end Endpoints

end

end SigmaModel.PenaltyPairMoments





