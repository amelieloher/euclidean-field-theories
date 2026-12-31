module

public import SigmaModel.Proofs.Stiff.RegularSize.WardSubtraction
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # Locality of contracted jets in RegularSizeEstimate (P2:L2641–2646). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Finset

private theorem attached_diameter {g : Grid} {m k : ℕ} (I : Fin m → g.Y)
    (s : Fin m → Fin k) (Z : Fin k → g.X) :
    diameter I ≤ diameter (g.index ∘ Z) + 2 * ∑ i, siteDist (g.index (Z (s i))) (I i) := by
  classical
  apply CompactQuartic.diameter_le I
  intro i j
  have hh := Bg.PathGeometry.dist_triangle (I i) (g.index (Z (s i))) (I j)
  have ht := Bg.PathGeometry.dist_triangle (g.index (Z (s i))) (g.index (Z (s j))) (I j)
  have hd := CompactQuartic.dist_le_diameter (g.index ∘ Z) (s i) (s j)
  rw [Bg.PathGeometry.dist_comm (I i) (g.index (Z (s i)))] at hh
  have hm (i : Fin m) : siteDist (g.index (Z (s i))) (I i) ≤
      ∑ i, siteDist (g.index (Z (s i))) (I i) :=
    single_le_sum (f := fun i => siteDist (g.index (Z (s i))) (I i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  dsimp only [Function.comp_apply] at hd
  have hi := hm i
  have hj := hm j
  omega

/-- Contract a localized outer jet against fields that attach every observation
label to one outer slot. Surjectivity leaves a summable weight at each fine site. -/
theorem localized_jet_contraction {g : Grid} (hg : g.Legal)
    {d m k : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin m → g.Y)
    (s : Fin m → Fin k) (honto : Function.Surjective s)
    (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (u : Fin k → g.X → Amb d)
    (hjet : ∀ (Z : Fin k → g.X) (v : Fin k → Amb d), (∀ i, ‖v i‖ ≤ 1) →
      |jet U q Z v| ≤ C * Real.exp (-a * diameter (g.index ∘ Z)))
    (hlocal : ∀ j x, ‖u j x‖ ≤ w j * Real.exp
      (-a * ∑ i ∈ univ.filter (fun i => s i = j), (siteDist (g.index x) (I i) : ℝ))) :
    |iteratedFDeriv ℝ k (normalizedExtension U) (fun x => (q x : Amb d)) u| ≤
      C * (∏ j, w j) *
        (((g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (a/2))^k) *
        Real.exp (-(a/4) * diameter I) := by
  classical
  choose i hi using honto
  let τ (Z : Fin k → g.X) : ℝ := ∑ b, (siteDist (g.index (Z (s b))) (I b) : ℝ)
  let W (Z : Fin k → g.X) : ℝ :=
    ∏ j, Real.exp (-(a/2) * siteDist (g.index (Z j)) (I (i j)))
  have hweight (Z : Fin k → g.X) :
      Real.exp (-a * diameter (g.index ∘ Z) - a * τ Z) ≤
        Real.exp (-(a/4) * diameter I) * W Z := by
    have hd : (diameter I : ℝ) ≤ diameter (g.index ∘ Z) + 2 * τ Z := by
      dsimp [τ]
      exact_mod_cast attached_diameter I s Z
    have hsum : (∑ j, (siteDist (g.index (Z j)) (I (i j)) : ℝ)) ≤ τ Z := by
      dsimp only [τ]
      rw [← Finset.sum_fiberwise Finset.univ s]
      apply Finset.sum_le_sum
      intro j _
      let f (b : Fin m) : ℝ := siteDist (g.index (Z (s b))) (I b)
      have hm : i j ∈ univ.filter (fun b => s b = j) :=
        mem_filter.mpr ⟨mem_univ _, hi j⟩
      have hb := single_le_sum (f := f) (fun b _ => Nat.cast_nonneg (siteDist
        (g.index (Z (s b))) (I b))) hm
      change f (i j) ≤ _ at hb
      have he : f (i j) = (siteDist (g.index (Z j)) (I (i j)) : ℝ) := by
        dsimp [f]
        rw [hi j]
      exact he ▸ hb
    have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ a/4 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ a/2 by positivity)
    have h₃ : 0 ≤ (a/4) * diameter (g.index ∘ Z) := by positivity
    dsimp only [W]
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by linarith)
  have hterm (Z : Fin k → g.X) :
      |jet U q Z (fun j => u j (Z j))| ≤
        (C * (∏ j, w j) * Real.exp (-(a/4) * diameter I)) * W Z := by
    have hp : (∏ j, ‖u j (Z j)‖) ≤ (∏ j, w j) * Real.exp (-a * τ Z) := by
      calc
        _ ≤ ∏ j, w j * Real.exp
            (-a * ∑ b ∈ univ.filter (fun b => s b = j),
              (siteDist (g.index (Z j)) (I b) : ℝ)) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hlocal j (Z j))
        _ = _ := by
          rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
          dsimp only [τ]
          have hf (j : Fin k) :
              (∑ b ∈ univ.filter (fun b => s b = j), (siteDist (g.index (Z j)) (I b) : ℝ)) =
                ∑ b ∈ univ.filter (fun b => s b = j), (siteDist (g.index (Z (s b))) (I b) : ℝ) :=
            sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
          simp_rw [hf]
          rw [sum_fiberwise]
    refine (abs_jet_le_mul_prod (hjet Z) _).trans ?_
    calc
      _ ≤ (C * Real.exp (-a * diameter (g.index ∘ Z))) *
          ((∏ j, w j) * Real.exp (-a * τ Z)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (C * ∏ j, w j) * Real.exp (-a * diameter (g.index ∘ Z) - a * τ Z) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring_nf
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (hweight Z) ?_).trans_eq (by ring)
        exact mul_nonneg hC (prod_nonneg fun j _ => hw j)
  let Q := (g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (a/2)
  have hmass : ∑ Z, W Z ≤ Q^k := by
    change (∑ Z : Fin k → g.X,
      ∏ j, Real.exp (-(a/2) * siteDist (g.index (Z j)) (I (i j)))) ≤ _
    rw [← Fintype.prod_sum (fun (j : Fin k) (x : g.X) =>
      Real.exp (-(a/2) * siteDist (g.index x) (I (i j))))]
    calc
      _ ≤ ∏ _j : Fin k, Q := by
        refine prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_)
        have h := CompactMinimumTools.fine_exp_mass g _
          (CompactMinimumComparison.block_card_bound g hg) (show 0 < a/2 by positivity) (I (i j))
        push_cast at h
        exact h
      _ = Q^k := by simp
  rw [iteratedFDeriv_site_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun Z _ => hterm Z)).trans ?_)
  rw [← Finset.mul_sum]
  have hN : 0 ≤ (C * ∏ j, w j) * Real.exp (-(a/4) * diameter I) :=
    mul_nonneg (mul_nonneg hC (prod_nonneg fun j _ => hw j)) (Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left hmass hN).trans_eq (by dsimp [Q]; ring)

private theorem sum_partition_fibre {m : ℕ} (c : OrderedFinpartition m)
    (j : Fin c.length) (f : Fin m → ℝ) :
    (∑ i ∈ univ.filter (fun i => (c.equivSigma.symm i).1 = j), f i) =
      ∑ i : Fin (c.partSize j), f (c.emb j i) := by
  classical
  symm
  apply Finset.sum_bij (fun i _ => c.emb j i)
  · intro b _
    exact mem_filter.mpr ⟨mem_univ _, by
      change (c.equivSigma.symm (c.equivSigma ⟨j, b⟩)).1 = j
      rw [Equiv.symm_apply_apply]⟩
  · intro b _ b' _ h
    exact eq_of_heq (Sigma.mk.inj (c.emb_injective h)).2
  · intro i hi
    obtain ⟨⟨k, b⟩, rfl⟩ := c.equivSigma.surjective i
    have hk := (mem_filter.mp hi).2
    rw [Equiv.symm_apply_apply] at hk
    change k = j at hk
    subst k
    exact ⟨b, mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- The derivative terms in the chain rule can be bounded separately by the size
of their outer derivative. Each inner derivative attaches precisely the labels of
its part to one fine site. -/
theorem localized_comp_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Grid} (hg : g.Legal) {d m : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin m → g.Y)
    (f : E → g.X → Amb d) (x : E) (v : Fin m → E) (c : OrderedFinpartition m)
    (w : Fin c.length → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hjet : ∀ (Z : Fin c.length → g.X) (u : Fin c.length → Amb d), (∀ i, ‖u i‖ ≤ 1) →
      |jet U q Z u| ≤ C * Real.exp (-a * diameter (g.index ∘ Z)))
    (hlocal : ∀ j y,
      ‖iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j) y‖ ≤
        w j * Real.exp (-a * ∑ i, (siteDist (g.index y) (I (c.emb j i)) : ℝ))) :
    |iteratedFDeriv ℝ c.length (normalizedExtension U) (fun x => (q x : Amb d))
      (fun j => iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j))| ≤
      C * (∏ j, w j) *
        (((g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (a/2))^c.length) *
        Real.exp (-(a/4) * diameter I) := by
  classical
  let s (i : Fin m) : Fin c.length := (c.equivSigma.symm i).1
  have hs : Function.Surjective s := by
    intro j
    refine ⟨c.emb j ⟨0, c.partSize_pos j⟩, ?_⟩
    change (c.equivSigma.symm (c.equivSigma ⟨j, ⟨0, c.partSize_pos j⟩⟩)).1 = j
    rw [Equiv.symm_apply_apply]
  apply localized_jet_contraction hg ha hC U q I s hs w hw _ hjet
  intro j y
  dsimp only [s]
  rw [sum_partition_fibre]
  exact hlocal j y

/-- The Faà di Bruno expansion with its occurrence labels left in the original
order, so that the full-length terms can be separated from the smaller ones. -/
theorem comp_jet_partition_sum {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {f : E → F} {U : F → G} {x : E}
    (hf : ContDiffAt ℝ m f x) (hU : ContDiffAt ℝ m U (f x)) (v : Fin m → E) :
    iteratedFDeriv ℝ m (U ∘ f) x v =
      ∑ c : OrderedFinpartition m, iteratedFDeriv ℝ c.length U (f x)
        (fun j => iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j)) := by
  rw [iteratedFDeriv_comp hU hf le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]


private theorem partition_atomic_of_length {m : ℕ} (c : OrderedFinpartition m)
    (h : c.length = m) : c = OrderedFinpartition.atomic m := by
  obtain ⟨len, sizes, pos, emb, mono, order, disjoint, cover⟩ := c
  change len = m at h
  subst len
  have hsum : ∑ i, sizes i = m := by
    have hc := Fintype.card_congr
      (OrderedFinpartition.equivSigma ⟨m, sizes, pos, emb, mono, order, disjoint, cover⟩)
    simpa [Fintype.card_sigma] using hc
  have hsize (i : Fin m) : sizes i = 1 := by
    have hh : ∑ k ∈ Finset.univ.erase i, 1 ≤ ∑ k ∈ Finset.univ.erase i, sizes k :=
      Finset.sum_le_sum fun k _ => pos k
    have he := Finset.sum_erase_add Finset.univ sizes (Finset.mem_univ i)
    have he' := Finset.sum_erase_add Finset.univ (fun _ : Fin m => 1) (Finset.mem_univ i)
    rw [hsum] at he
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he'
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hh
    have := pos i
    omega
  obtain rfl : sizes = fun _ => 1 := funext hsize
  have he : (fun i => emb i 0) = id := by
    apply StrictMono.eq_id
    simpa using order
  have he' : emb = fun i _ => i := by
    funext i j
    have : j = 0 := Subsingleton.elim _ _
    rw [this]
    exact congrFun he i
  subst emb
  rfl

/-- After the top term is removed, the composed derivative uses only smaller
outer derivatives. The cost is uniform in the volume at a fixed block side. -/
theorem localized_comp_lower_terms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Grid} (hg : g.Legal) {d m : ℕ} {a C B : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin m → g.Y)
    {f : E → g.X → Amb d} {x : E} (hq : f x = fun y => (q y : Amb d)) (v : Fin m → E)
    (hf : ContDiffAt ℝ m f x) (hU : ContDiffAt ℝ m (normalizedExtension U) (f x))
    (hjet : ∀ k, 1 ≤ k → k < m → ∀ (Z : Fin k → g.X) (u : Fin k → Amb d), (∀ i, ‖u i‖ ≤ 1) →
      |jet U q Z u| ≤ C * Real.exp (-a * diameter (g.index ∘ Z)))
    (hlocal : ∀ k ≤ m, ∀ (emb : Fin k → Fin m) y,
      ‖iteratedFDeriv ℝ k f x (v ∘ emb) y‖ ≤
        B * Real.exp (-a * ∑ i, (siteDist (g.index y) (I (emb i)) : ℝ))) :
    |iteratedFDeriv ℝ m (normalizedExtension U ∘ f) x v -
      iteratedFDeriv ℝ m (normalizedExtension U) (f x) (fun i => fderiv ℝ f x (v i))| ≤
      C * ((Fintype.card (OrderedFinpartition m) : ℝ) *
        (1 + B * ((g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (a/2)))^m) *
        Real.exp (-(a/4) * diameter I) := by
  classical
  let F (c : OrderedFinpartition m) :=
    iteratedFDeriv ℝ c.length (normalizedExtension U) (f x)
      (fun j => iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j))
  let K := ((g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (a/2))
  let e := Real.exp (-(a/4) * diameter I)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (by positivity)).le
  have htop : F (OrderedFinpartition.atomic m) =
      iteratedFDeriv ℝ m (normalizedExtension U) (f x) (fun i => fderiv ℝ f x (v i)) := by
    change iteratedFDeriv ℝ m (normalizedExtension U) (f x)
      (fun i => iteratedFDeriv ℝ 1 f x fun _ => v i) = _
    simp only [iteratedFDeriv_one_apply]
  have hsmall (c : OrderedFinpartition m) (hc : c ≠ OrderedFinpartition.atomic m) :
      |F c| ≤ C * (1+B*K)^m * e := by
    have hl : c.length < m :=
      lt_of_le_of_ne c.length_le (fun h => hc (partition_atomic_of_length c h))
    have h := localized_comp_term hg ha hC U q I f x v c (fun _ => B) (fun _ => hB)
      (hjet c.length (c.length_pos hm) hl) (fun j => hlocal _ (c.partSize_le j) (c.emb j))
    have hb : |F c| ≤ C * (B*K)^c.length * e := by
      change _ ≤ C * (∏ _ : Fin c.length, B) * K^c.length * e at h
      simpa only [F, hq, mul_assoc, mul_pow, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] using h
    have hp : (B*K)^c.length ≤ (1+B*K)^m := by
      exact (pow_le_pow_left₀ (mul_nonneg hB hK) (by linarith : B*K ≤ 1+B*K) _).trans
        (pow_le_pow_right₀ (by linarith [mul_nonneg hB hK]) c.length_le)
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
      (Real.exp_nonneg _))
  rw [← htop, comp_jet_partition_sum hf hU, ←
    Finset.sum_erase_add Finset.univ F (Finset.mem_univ (OrderedFinpartition.atomic m)),
    add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun c hc => hsmall c (Finset.mem_erase.mp hc).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.erase (OrderedFinpartition.atomic m)).card : ℕ) : ℝ) ≤
      (Fintype.card (OrderedFinpartition m) : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  exact (mul_le_mul_of_nonneg_right hc (by dsimp [e]; positivity)).trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
