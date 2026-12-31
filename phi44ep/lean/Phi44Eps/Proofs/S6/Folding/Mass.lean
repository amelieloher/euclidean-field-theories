module

public import Phi44Eps.Proofs.S6.Folding.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units

/-!
# The masses of the sets of edges (paper, Step 2 of Lemma 6.7, lines 1500–1513)

`mass J τ P ω f` is the sum over the signs of `f` times the term of `ω`. The sum over all `ω` is the unnormalised expectation of `f` (`sum_mass`), and the masses of
functions with nonnegative coefficients are nonnegative (`mass_nonneg`). On the event `𝒢 = U` the spins in `U` have the law with the couplings `J^-` and are independent of all
other spins (`sum_mass_eq`). If `v ∉ 𝒢`, then `σ(v)` and `σ(v̄)` agree wherever the term does not vanish, so no exchange along a path is needed.
-/

@[expose] public noncomputable section

open Finset

namespace Phi44Eps.Proofs.Fold

open Signs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum over the signs of `f` times the term of the set `ω` of edges. -/
def mass (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) (ω : Finset (V × V)) (f : (V → ℤˣ) → ℝ) : ℝ :=
  ∑ s, planeWeight J τ P s * edgeWeight J τ P ω s * f s

variable {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

theorem mass_nonneg (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (ω : Finset (V × V)) {f : (V → ℤˣ) → ℝ} (hf : f ∈ signCone V) :
    0 ≤ mass J τ P ω f :=
  sum_nonneg_of_mem (mul_mem (mul_mem (planeWeight_mem hJ) (edgeWeight_mem hJ h ω)) hf)

theorem sum_mass (hJ : J.IsSymm) (h : IsFolding J τ P) (f : (V → ℤˣ) → ℝ) : ∑ ω, mass J τ P ω f = ∑ s, signWeight 1 J 0 s * f s := by
  simp only [mass]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [signWeight_eq hJ h, sum_mul]

theorem mass_comp (h : IsFolding J τ P) (ω : Finset (V × V)) (f : (V → ℤˣ) → ℝ) : mass J τ P ω (fun s => f (s ∘ τ)) = mass J τ P ω f := by
  refine Fintype.sum_equiv ((h.involutive.toPerm τ).arrowCongr (Equiv.refl ℤˣ)) _ _ fun s => ?_
  have hs : (h.involutive.toPerm τ).arrowCongr (Equiv.refl ℤˣ) s = s ∘ τ := rfl
  rw [hs, edgeWeight_comp h, planeWeight_congr fun x hx => ?_]
  obtain ⟨h₁, h₂⟩ := mem_planeSites.1 hx
  rw [Function.comp_apply, h.fixed x h₁ h₂]

/-- If `v ∉ 𝒢`, then `σ(v)` can be replaced by `σ(v̄)`. -/
theorem mass_mirror (h : IsFolding J τ P) {ω : Finset (V × V)} {v : V} (hv : v ∈ P) (hv' : v ∉ freeSet P τ ω) (f : (V → ℤˣ) → ℝ) :
    mass J τ P ω (fun s => f s * sg v s) = mass J τ P ω (fun s => f s * sg (τ v) s) := by
  refine sum_congr rfl fun s _ => ?_
  by_cases hω : edgeWeight J τ P ω s = 0
  · rw [hω, mul_zero, zero_mul, zero_mul]
  · have hs := eq_of_edgeWeight_ne_zero h hω hv hv'
    simp only [sg, hs]

omit [Fintype V] in
theorem flipOn_flipOn (U : Finset V) : Function.Involutive (flipOn U) := fun s => by
  funext x
  by_cases hx : x ∈ U <;> simp [flipOn, hx]

/-- A function that changes its sign when the spins in `𝒢` do has the mass zero. -/
theorem mass_eq_zero_of_flip (h : IsFolding J τ P) {ω : Finset (V × V)} {f : (V → ℤˣ) → ℝ}
    (hf : ∀ s, f (flipOn (freeSet P τ ω) s) = -f s) : mass J τ P ω f = 0 := by
  have key : mass J τ P ω f = -mass J τ P ω f := by
    conv_rhs => rw [mass, ← sum_neg_distrib]
    refine Fintype.sum_equiv ((flipOn_flipOn (freeSet P τ ω)).toPerm _) _ _ fun s => ?_
    have hp : planeWeight J τ P (flipOn (freeSet P τ ω) s) = planeWeight J τ P s := planeWeight_congr fun x hx => by
      have hx' : x ∉ freeSet P τ ω := fun hc => (mem_planeSites.1 hx).1 (freeSet_subset hc)
      simp [flipOn, hx']
    have he : edgeWeight J τ P ω (flipOn (freeSet P τ ω) s) = edgeWeight J τ P ω s :=
      prod_congr rfl fun p hp => by rw [edgeEnergy_flip h freeSet_subset (isolated_freeSet hp)]
    rw [Function.Involutive.coe_toPerm, hf, hp, he]
    ring
  linarith

/-! ### Resampling the spins in `U` -/

/-- The signs on `U`. -/
def restr (U : Finset V) (s : V → ℤˣ) : U → ℤˣ := fun x => s x

/-- The signs `t` on `U`, and `s` elsewhere. -/
def patch (U : Finset V) (t : U → ℤˣ) (s : V → ℤˣ) : V → ℤˣ := fun x => if hx : x ∈ U then t ⟨x, hx⟩ else s x

/-- If `K` does not see the spins in `U`, then these spins have the law with the weight `a`. -/
theorem resample (U : Finset V) (a g : (U → ℤˣ) → ℝ) (K : (V → ℤˣ) → ℝ) (hK : ∀ s s', (∀ x ∉ U, s' x = s x) → K s' = K s) :
    (∑ t, a t) * ∑ s, a (restr U s) * K s * g (restr U s) = (∑ t, a t * g t) * ∑ s, a (restr U s) * K s := by
  have hinv : Function.Involutive fun q : (U → ℤˣ) × (V → ℤˣ) => (restr U q.2, patch U q.1 q.2) := by
    rintro ⟨t, s⟩
    refine Prod.ext ?_ ?_
    · funext x
      simp [restr, patch]
    · funext x
      by_cases hx : x ∈ U <;> simp [restr, patch, hx]
  rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun q => ?_
  have h₁ : restr U (patch U q.1 q.2) = q.1 := by
    funext x
    simp [restr, patch]
  have h₂ : K (patch U q.1 q.2) = K q.2 := hK _ _ fun x hx => by simp [patch, hx]
  simp only [Function.Involutive.coe_toPerm, h₁, h₂]
  ring

/-! ### The event `𝒢 = U` -/

omit [Fintype V] in
/-- The bonds inside `U` give the weights of the two layers. -/
private theorem prod_exp_inside {U : Finset V} (hU : U ⊆ P) (s : V → ℤˣ) :
    ∏ p ∈ U ×ˢ U, Real.exp (edgeEnergy J τ P p s) =
      Real.exp (-∑ u ∈ U, foldedMatrix J τ u u) * (signWeight 1 (fun u v : U => foldedMatrix J τ u v) 0 (restr U s) *
        signWeight 1 (fun u v : U => foldedMatrix J τ u v) 0 (restr U (s ∘ τ))) := by
  have hE (s : V → ℤˣ) : signWeight 1 (fun u v : U => foldedMatrix J τ u v) 0 (restr U s) =
      Real.exp (∑ u ∈ U, ∑ v ∈ U, foldedMatrix J τ u v / 2 * (sg u s * sg v s)) := by
    refine congrArg Real.exp ?_
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, signField_one_apply]
    rw [sum_div, ← sum_coe_sort U]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_div, ← sum_coe_sort U]
    refine sum_congr rfl fun v _ => ?_
    simp only [restr, sg]
    ring
  rw [← Real.exp_sum, hE, hE, ← Real.exp_add, ← Real.exp_add, sum_product, ← sum_neg_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_add_distrib, ← sum_ite_eq_of_mem U u (fun _ => -foldedMatrix J τ u u) hu, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hc (x : V) : sg x (s ∘ τ) = sg (τ x) s := rfl
  simp only [edgeEnergy, hU hu, hU hv, and_self, ite_true, hc]
  split_ifs with huv
  · subst huv
    linear_combination -(foldedMatrix J τ u u / 2) * (sg_sq u s + sg_sq (τ u) s)
  · ring

/-- The terms with `𝒢 = U` are the bonds inside `U` times a sum over the edges that do not lie in `U`. -/
private theorem sum_edgeWeight_eq {U : Finset V} (hU : U ⊆ P) (s : V → ℤˣ) :
    ∑ ω with freeSet P τ ω = U, edgeWeight J τ P ω s = (∏ p ∈ U ×ˢ U, Real.exp (edgeEnergy J τ P p s)) *
      ∑ ω ∈ (U ×ˢ U)ᶜ.powerset with freeSet P τ ω = U, edgeWeight J τ P ω s := by
  have hexp : ∏ p ∈ U ×ˢ U, Real.exp (edgeEnergy J τ P p s) = ∑ ω ∈ (U ×ˢ U).powerset, edgeWeight J τ P ω s := by
    simp only [edgeWeight]
    rw [← prod_one_add]
    exact prod_congr rfl fun p _ => (add_sub_cancel _ _).symm
  rw [hexp, sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun q => q.1 ∪ q.2) (fun ω => (ω ∩ U ×ˢ U, ω ∩ (U ×ˢ U)ᶜ)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h₁, h₂⟩ := mem_product.1 hq
    exact mem_filter.2 ⟨mem_univ _, (freeSet_union_eq_iff hU (mem_powerset.1 h₁)).2 (mem_filter.1 h₂).2⟩
  · intro ω hω
    refine mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ?_⟩⟩
    refine (freeSet_union_eq_iff hU (inter_subset_right (s₁ := ω))).1 ?_
    rw [← inter_union_distrib_left, union_compl, inter_univ]
    exact (mem_filter.1 hω).2
  · intro q hq
    obtain ⟨h₁, h₂⟩ := mem_product.1 hq
    have h₁ := mem_powerset.1 h₁
    have h₂ := mem_powerset.1 (mem_filter.1 h₂).1
    refine Prod.ext ?_ ?_ <;> ext p <;> have h₁ := @h₁ p <;> have h₂ := @h₂ p <;> rw [mem_compl] at h₂ <;>
      simp only [mem_inter, mem_union, mem_compl] <;> tauto
  · intro ω _
    change ω ∩ U ×ˢ U ∪ ω ∩ (U ×ˢ U)ᶜ = ω
    rw [← inter_union_distrib_left, union_compl, inter_univ]
  · intro q hq
    obtain ⟨h₁, h₂⟩ := mem_product.1 hq
    refine (prod_union ?_).symm
    exact disjoint_compl_right.mono (mem_powerset.1 h₁) (mem_powerset.1 (mem_filter.1 h₂).1)

/-- On the event `𝒢 = U` the spins in `U` are independent of the rest and have the couplings `J^-` (line 1511). -/
private theorem sum_mass_inside (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    ∑ ω with freeSet P τ ω = U, mass J τ P ω (fun s => sg u s * sg v s) =
      ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U u v * ∑ ω with freeSet P τ ω = U, mass J τ P ω 1 := by
  let a : (U → ℤˣ) → ℝ := signWeight 1 (fun u v : U => foldedMatrix J τ u v) 0
  let K (s : V → ℤˣ) : ℝ := planeWeight J τ P s * (Real.exp (-∑ u ∈ U, foldedMatrix J τ u u) * a (restr U (s ∘ τ)) *
    ∑ ω ∈ (U ×ˢ U)ᶜ.powerset with freeSet P τ ω = U, edgeWeight J τ P ω s)
  have hK (s s' : V → ℤˣ) (hs : ∀ x ∉ U, s' x = s x) : K s' = K s := by
    have h₁ : planeWeight J τ P s' = planeWeight J τ P s := planeWeight_congr fun x hx => hs x fun hc => (mem_planeSites.1 hx).1 (hU hc)
    have h₂ : restr U (s' ∘ τ) = restr U (s ∘ τ) := by
      funext x
      exact hs _ fun hc => h.not_mem_of_mem x (hU x.2) (hU hc)
    simp only [K, h₁, h₂]
    congr 2
    refine sum_congr rfl fun ω hω => prod_congr rfl fun p hp => ?_
    obtain ⟨hω₁, hω₂⟩ := mem_filter.1 hω
    rw [edgeEnergy_congr h hU (hω₂ ▸ isolated_freeSet hp) (mem_compl.1 (mem_powerset.1 hω₁ hp)) hs]
  have hsum (f : (V → ℤˣ) → ℝ) : ∑ ω with freeSet P τ ω = U, mass J τ P ω f = ∑ s, a (restr U s) * K s * f s := by
    simp only [mass]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← mul_sum, sum_edgeWeight_eq hU, prod_exp_inside hU]
    simp only [K, a]
    ring
  have ha : 0 < ∑ t, a t := sum_signWeight_pos _ _ _
  have hG : ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U u v = (∑ t, a t * (((t ⟨u, hu⟩ : ℤ) : ℝ) * ((t ⟨v, hv⟩ : ℤ) : ℝ))) / ∑ t, a t := by
    rw [ferroTwoPointOn, dite_eq_left ⟨hu, hv⟩]
    refine (ferroExpect_top 1 _ 0 _).trans ?_
    simp only [signField_one_apply]
    rfl
  have hr := resample U a (fun t => ((t ⟨u, hu⟩ : ℤ) : ℝ) * ((t ⟨v, hv⟩ : ℤ) : ℝ)) K hK
  rw [hsum, hsum, hG, div_mul_eq_mul_div, eq_div_iff ha.ne', mul_comm]
  simp only [Pi.one_apply, mul_one]
  exact hr

/-- **The contribution of the event `𝒢 = U`** to `E[σ(u)σ(v)] - E[σ(u)σ(v̄)]` (lines 1502–1513). -/
theorem sum_mass_eq (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    ∑ ω with freeSet P τ ω = U, (mass J τ P ω (fun s => sg u s * sg v s) - mass J τ P ω (fun s => sg u s * sg (τ v) s)) =
      ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U u v * ∑ ω with freeSet P τ ω = U, mass J τ P ω 1 := by
  by_cases hvU : v ∈ U
  · have hzero {x : V} (hx : x ∉ U) : ∀ ω ∈ ({ω | freeSet P τ ω = U} : Finset _), mass J τ P ω (fun s => sg x s * sg v s) = 0 := fun ω hω =>
      mass_eq_zero_of_flip h fun s => by
        rw [(mem_filter.1 hω).2]
        simp [sg, flipOn, hx, hvU]
    have hmirror (ω : Finset (V × V)) : mass J τ P ω (fun s => sg u s * sg (τ v) s) = mass J τ P ω (fun s => sg (τ u) s * sg v s) := by
      rw [← mass_comp h ω fun s => sg (τ u) s * sg v s]
      simp only [sg, Function.comp_apply, h.involutive u]
    rw [sum_sub_distrib, sum_congr rfl fun ω _ => hmirror ω, sum_eq_zero (hzero fun hc => h.not_mem_of_mem u hu (hU hc)), sub_zero]
    by_cases huU : u ∈ U
    · exact sum_mass_inside h hU huU hvU
    · rw [sum_eq_zero (hzero huU), ferroTwoPointOn, dite_eq_right fun hc => huU hc.1, zero_mul]
  · rw [ferroTwoPointOn, dite_eq_right fun hc => hvU hc.2, zero_mul]
    refine sum_eq_zero fun ω hω => ?_
    rw [mass_mirror h hv (by rwa [(mem_filter.1 hω).2]), sub_self]

end Phi44Eps.Proofs.Fold
