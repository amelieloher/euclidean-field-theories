module

public import SigmaModel.Proofs.Loc.Reflection.Product
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Loc.Reflection.Bare

/-! Passing reflection and positivity through one observation (L2799). -/

public section

open MeasureTheory

namespace SigmaModel.LocReflectionProof

open LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)

@[expose] noncomputable def blockAt (x : X.Grp (i + 1)) (q : Config (X.Grp i) n) (v : Sph n) : ℝ :=
  (g i).blockKernel (b i) (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) x k) : Amb n)) v

private theorem block_congr {m : ℕ} (G : StepGrid) (c : ℝ) {s t : Lattice → Amb m}
    (h : ∀ k ∈ G.block, s k = t k) (v : Amb m) :
    G.blockKernel c s v = G.blockKernel c t v := by
  have hm : G.mean s = G.mean t :=
    Finset.sum_congr rfl fun k hk => congrArg (G.weight k • ·) (h k hk)
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

private theorem kernel_continuous {S : Type} {m : ℕ} (G : StepGrid) (c : ℝ)
    (hBlock : BlockKernel.Stmt) {A : ℕ → ℝ}
    (hn : 2 ≤ m) (hg : G.IsRegular A) (hb : 0 < c) (site : Lattice → S) :
    Continuous (fun p : Config S m × Sph m =>
      G.blockKernel c (fun k => (p.1 (site k) : Amb m)) p.2) := by
  let e (p : Config S m × Sph m) : (G.block → Amb m) × Amb m :=
    (fun k => (p.1 (site k) : Amb m), p.2)
  have he : Continuous e := by
    refine (continuous_pi fun k => ?_).prodMk ?_
    · exact continuous_subtype_val.comp ((continuous_apply (site k)).comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  refine ((hBlock m G A c hn hg hb).1.continuous.comp he).congr fun p => ?_
  let s (k : Lattice) : Amb m := if h : k ∈ G.block then (e p).1 ⟨k, h⟩ else 0
  let t (k : Lattice) : Amb m := p.1 (site k)
  change G.blockKernel c s (p.2 : Amb m) = G.blockKernel c t (p.2 : Amb m)
  have hst (k : Lattice) (hk : k ∈ G.block) : s k = t k := dite_eq_left hk
  exact block_congr G c hst (p.2 : Amb m)

private theorem transition_reflect
    {r : X.Grp i → X.Grp i} {s : X.Grp (i + 1) → X.Grp (i + 1)}
    (hs : Function.Involutive s)
    (hK : ∀ x q v, blockAt X g b i (s x) q v = blockAt (n := n) X g b i x (q ∘ r) v)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    X.locTransition g b i q (V ∘ s) = X.locTransition g b i (q ∘ r) V := by
  let e : X.Grp (i + 1) ≃ X.Grp (i + 1) := ⟨s, s, hs, hs⟩
  change (∏ x, blockAt X g b i x q (V (s x))) = ∏ x, blockAt X g b i x (q ∘ r) (V x)
  refine (Fintype.prod_equiv e _ (fun x => blockAt X g b i (s x) q (V x)) ?_).trans ?_
  · intro x
    change blockAt X g b i x q (V (s x)) = blockAt X g b i (s (s x)) q (V (s x))
    rw [hs]
  · exact Finset.prod_congr rfl fun x _ => hK x q (V x)

private theorem invariant_update {U V : Type*} [MeasurableSpace U] (ρ : Measure U)
    {D : U → ℝ} {T : U → V → ℝ} {r : U ≃ᵐ U} {s : V → V}
    (hr : MeasurePreserving r ρ ρ) (hD : ∀ q, D (r q) = D q)
    (hT : ∀ q v, T q (s v) = T (r q) v)
    (v : V) :
    (∫ q, D q * T q (s v) ∂ρ) = ∫ q, D q * T q v ∂ρ := by
  calc
    _ = ∫ q, D (r q) * T (r q) v ∂ρ :=
      integral_congr_ae (ae_of_all _ fun q => congrArg₂ (· * ·) (hD q).symm (hT q v))
    _ = _ := hr.integral_comp' (fun q => D q * T q v)

theorem observe_invariant (β : ℝ) (hn : 0 < n)
    {r : X.Grp i → X.Grp i} {s : X.Grp (i + 1) → X.Grp (i + 1)}
    (hr : Function.Involutive r) (hs : Function.Involutive s)
    (hK : ∀ x q v, blockAt X g b i (s x) q v = blockAt (n := n) X g b i x (q ∘ r) v)
    (hD : ∀ q, X.locDensity (n := n) g b β i (q ∘ r) = X.locDensity g b β i q)
    (V : Config (X.Grp (i + 1)) n) :
    X.locDensity g b β (i + 1) (V ∘ s) = X.locDensity g b β (i + 1) V := by
  let r' (q : Config (X.Grp i) n) := q ∘ r
  let s' (v : Config (X.Grp (i + 1)) n) := v ∘ s
  have hrr : Function.Involutive r' := fun q => funext fun x => congrArg q (hr x)
  let e : Config (X.Grp i) n ≃ᵐ Config (X.Grp i) n :=
    { toEquiv := ⟨r', r', hrr, hrr⟩
      measurable_toFun := measurable_reflect r
      measurable_invFun := measurable_reflect r }
  have hpres : MeasurePreserving e (productUnif (X.Grp i) n) (productUnif (X.Grp i) n) :=
    product_reflect hn hr
  have hI :
      (∫ q, X.locDensity g b β i q * X.locTransition g b i q (s' V)
        ∂productUnif (X.Grp i) n) =
        ∫ q, X.locDensity g b β i q * X.locTransition g b i q V
          ∂productUnif (X.Grp i) n :=
    invariant_update (D := X.locDensity g b β i) (T := X.locTransition g b i)
      (r := e) (s := s') (productUnif (X.Grp i) n) hpres hD
      (transition_reflect X g b i hs hK) V
  calc
    _ = _ := density_succ X g b β i (s' V)
    _ = _ := hI
    _ = _ := (density_succ X g b β i V).symm

theorem observe_positive (β : ℝ) (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hg : ∀ j < i + 1, (g j).IsRegular A ∧ 0 < b j)
    (R : Set (X.Grp i)) (S : Set (X.Grp (i + 1)))
    {r : X.Grp i → X.Grp i} {s : X.Grp (i + 1) → X.Grp (i + 1)}
    (hs : Function.Involutive s) (hS : ∀ x, s x ∈ S ↔ x ∉ S)
    (hK : ∀ x q v, blockAt X g b i (s x) q v = blockAt (n := n) X g b i x (q ∘ r) v)
    (hdep : ∀ x ∈ S, ∀ v, DependsOn (fun q => blockAt (n := n) X g b i x q v) R)
    (hRP : HalfPositive (X.locMarginal (n := n) g b β i) R r) :
    HalfPositive (X.locMarginal (n := n) g b β (i + 1)) S s := by
  unfold HalfPositive
  intro f hf ⟨C, hC⟩ hd
  let _ := isProbabilityMeasure_sphUnif (n := n) (by omega)
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨hgi, hbi⟩ := hg i (Nat.lt_succ_self i)
  let K := blockAt (n := n) X g b i
  have hc (x) : Continuous (fun p : Config (X.Grp i) n × Sph n => K x p.1 p.2) :=
    kernel_continuous (g i) (b i) hBlock hn hgi hbi ((X.per i).siteOf (g i) (X.per (i + 1)) x)
  have hp (x) (q : Config (X.Grp i) n) :=
    (hBlock n (g i) A (b i) hn hgi hbi).2 (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) x k))
  have hi (x q) : Integrable (K x q) (sphUnif n) :=
    ((hc x).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨F, hF, hCF, hDF, heq⟩ := factor_reflected_test K (by omega) R S hs hS
    (fun x => (hc x).measurable) (fun x q v => ((hp x q).1 v).le) hi
    (fun x q => (hp x q).2) hK hdep hf hC hd
  have htest : Measurable (fun V => f V * f (V ∘ s)) :=
    hf.mul (hf.comp (measurable_reflect s))
  have htestC (V) : |f V * f (V ∘ s)| ≤ C * C := by
    rw [abs_mul]
    exact mul_le_mul (hC V) (hC (V ∘ s)) (abs_nonneg _) ((abs_nonneg _).trans (hC V))
  rw [integral_marginal_succ X g b β hBlock A hn hg htest htestC]
  change 0 ≤ ∫ q, (∫ V, (f V * f (V ∘ s)) * (∏ x, K x q (V x))
    ∂productUnif (X.Grp (i + 1)) n) ∂X.locMarginal g b β i
  simpa only [heq] using hRP F hF ⟨C, hCF⟩ hDF

end SigmaModel.LocReflectionProof
