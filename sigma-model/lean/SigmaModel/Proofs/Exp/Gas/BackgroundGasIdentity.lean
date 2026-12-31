module

public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Final
public import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# BackgroundGasIdentity (L1680–L1693, L1703–L1719, L1739)

Apply Mayer–Ursell to the masked activities with forbidden supports set to zero.
Absolute summability permits grouping the logarithm by anchor, support, and graph.
-/

public section

open Classical

namespace SigmaModel

open Bg.Polymer

private theorem exists_isometric_complex_hom (𝕜 : Type) [RCLike 𝕜] :
    ∃ φ : 𝕜 →+* ℂ, ∀ x, ‖φ x‖ = ‖x‖ := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · refine ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom, fun x => ?_⟩
    change ‖((RCLike.realRingEquiv h x : ℝ) : ℂ)‖ = ‖x‖
    rw [Complex.norm_real]
    exact (RCLike.realLinearIsometryEquiv h).norm_map x
  · refine ⟨(RCLike.complexRingEquiv h).toRingHom, fun x => ?_⟩
    exact RCLike.norm_to_complex x

private theorem mayer_rclike {𝕜 P G : Type} [RCLike 𝕜] [Fintype P]
    (supp : P → Finset G) (κ cost : P → ℝ) (z : P → 𝕜)
    (hs : ∀ p, (supp p).Nonempty) (hKP : KP supp κ cost)
    (hz : ∀ p, ‖z p‖ ≤ κ p) :
    let W := fun c : Tuple P =>
      ((factorialWeight c * ursell (tupleGraph supp c) : ℝ) : 𝕜) * ∏ i, z (c.2 i)
    Summable (fun c => ‖W c‖) ∧ (∑ D with pairwiseDisjoint supp D, ∏ p ∈ D, z p) =
      NormedSpace.exp (∑' c, W c) := by
  classical
  intro W
  obtain ⟨φ, hφ⟩ := exists_isometric_complex_hom 𝕜
  have hi : Isometry φ := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφ]
  obtain ⟨_, hsW, hgas⟩ := Bg.MayerUrsell.proof supp κ cost (φ ∘ z) hs hKP
    (fun p => by simpa only [Function.comp_apply, hφ] using hz p) Summable.of_finite
  have hreal (x : ℝ) : φ (x : 𝕜) = (x : ℂ) := by
    change (φ.comp (algebraMap ℝ 𝕜)) x = _
    rw [Complex.ringHom_eq_ofReal_of_continuous
      (f := φ.comp (algebraMap ℝ 𝕜)) (hi.continuous.comp RCLike.continuous_ofReal)]
    rfl
  have hW (c : Tuple P) :
      φ (W c) = clusterWeight supp (fun d => ∏ i, (φ ∘ z) (d.2 i)) c := by
    change φ (((factorialWeight c * ursell (tupleGraph supp c) : ℝ) : 𝕜) *
      ∏ i, z (c.2 i)) = _
    simp [clusterWeight, hreal]
  have hsum : Summable (fun c => ‖W c‖) := by
    simpa only [← hW, hφ] using hsW
  refine ⟨hsum, hi.injective ?_⟩
  rw [Finset.sum_filter, map_sum, NormedSpace.map_exp φ hi.continuous,
    hsum.of_norm.map_tsum φ hi.continuous]
  simp only [hW]
  rw [← Complex.exp_eq_exp_ℂ, ← hgas, tsum_fintype]
  apply Finset.sum_congr rfl
  intro D _
  by_cases h : pairwiseDisjoint supp D <;> simp [gasWeight, h]

private theorem kp_of_site {P G : Type} [Fintype P]
    (supp : P → Finset G) (κ : P → ℝ) (A δ : ℝ)
    (hκ : ∀ p, 0 ≤ κ p) (hA : 0 < A) (hδ : A * δ ≤ 1)
    (hsite : ∀ y, (∑ q with y ∈ supp q, κ q * Real.exp ((supp q).card / A)) ≤ δ) :
    KP supp κ (fun p => (supp p).card / A) := by
  refine ⟨hκ, fun p => by positivity, fun _ => Summable.of_finite, fun p => ?_⟩
  rw [tsum_fintype]
  let w := fun q => κ q * Real.exp ((supp q).card / A)
  have hw (q : P) : 0 ≤ w q := mul_nonneg (hκ q) (Real.exp_pos _).le
  calc
    (∑ q, @ite ℝ (Disjoint (supp p) (supp q)) (Classical.propDecidable _) 0 (w q)) ≤
        ∑ q, ∑ y ∈ supp p, if y ∈ supp q then w q else 0 := by
      apply Finset.sum_le_sum
      intro q _
      by_cases h : Disjoint (supp p) (supp q)
      · rw [ite_eq_left h]
        exact Finset.sum_nonneg fun y _ => by split <;> simp [hw]
      · obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.mp h
        rw [ite_eq_right h]
        simpa only [ite_eq_left hy'] using
          (Finset.single_le_sum (f := fun x => if x ∈ supp q then w q else 0)
            (fun x _ => by split <;> simp [hw]) hy)
    _ = ∑ y ∈ supp p, ∑ q with y ∈ supp q, w q := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _ ∈ supp p, δ := Finset.sum_le_sum fun y _ => hsite y
    _ = (supp p).card * δ := by simp
    _ ≤ (supp p).card / A := by
      have hd : δ ≤ 1 / A := (le_div_iff₀ hA).mpr (by simpa [mul_comm] using hδ)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (supp p).card)

private theorem one_le_spanningTreeCount {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : G.Connected) : 1 ≤ spanningTreeCount G := by
  obtain ⟨T, hTG, hT⟩ := h.exists_isTree_le
  apply Finset.card_pos.mpr
  refine ⟨T.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
  · intro e he
    simpa using (SimpleGraph.edgeSet_mono hTG) (by simpa using he)
  · simpa using hT

private theorem short_value {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G]
    {n r : ℕ} {T : Periods G} {u B : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} (h : T.JetLe r u o E f B) (hu : 0 < u)
    (V : Config G n) (hV : T.Short u E V) : ‖f V‖ ≤ B := by
  obtain ⟨b, hb, hj⟩ := h
  have hshort e (he : e ∈ E) := (hV e he).trans_lt (by linarith : u < 4 * u)
  have hzero (k : ℕ) (hk : k ≤ r) := hj k hk V hshort 0 (by
    intro j x v
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity)
  have hbound := hzero 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at hbound
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 V = V := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (0 : Fin 0 → G → Skew n) 0 V)‖ ≤ b 0 at hbound
  rw [hrot] at hbound
  exact hbound.trans ((Finset.single_le_sum (fun k hk =>
    (norm_nonneg _).trans (hzero k (by simpa using hk))) (by simp)).trans hb)

private theorem support_nonempty_of_base {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    {C : Finset Λ} (hC : S.IsBase C) : (S.support C).Nonempty := by
  obtain ⟨⟨l, hl⟩⟩ := hC.1.nonempty
  obtain ⟨y, hy⟩ := hS.supp_nonempty l
  exact ⟨y, Finset.mem_biUnion.mpr ⟨l, hl, hy⟩⟩

private noncomputable def gasSupport {𝕜 G Λ : Type} [RCLike 𝕜] [Zero G] {n : ℕ}
    (S : Selections 𝕜 n G Λ) (C : Finset Λ) : Finset G :=
  if (S.support C).Nonempty then S.support C else {0}

private theorem gasSupport_eq {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    {C : Finset Λ} (hC : S.IsBase C) : gasSupport S C = S.support C :=
  ite_eq_left (support_nonempty_of_base hS hC)

private theorem base_test_iff {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} {V : Config G n}
    {C : Finset Λ} (hC : S.IsBase C) :
    S.test T u V C ↔ T.Short u (S.graph T C) V := by
  simp [Selections.test, hC.2.2, Periods.Short, not_lt]

private noncomputable def activity {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)
    (B : Finset G) (V : Config G n) (C : Finset Λ) : 𝕜 :=
  if S.IsBase C ∧ Disjoint (S.support C) B ∧ T.Short u (S.graph T C) V
  then S.weight C V else 0

private theorem gas_sum_eq {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] [Fintype Λ]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    (B : Finset G) (V : Config G n) :
    (∑ Γ with pairwiseDisjoint S.support Γ ∧ ∀ C ∈ Γ, S.IsBase C ∧ Disjoint (S.support C) B,
        ∏ C ∈ Γ, S.member T u C V) =
      ∑ Γ with pairwiseDisjoint (gasSupport S) Γ, ∏ C ∈ Γ, activity S T u B V C := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Γ _
  by_cases hv : ∀ C ∈ Γ, S.IsBase C ∧ Disjoint (S.support C) B
  · have hd : pairwiseDisjoint (gasSupport S) Γ ↔ pairwiseDisjoint S.support Γ := by
      unfold pairwiseDisjoint
      constructor <;> intro h C hC D hD hne
      · simpa only [gasSupport_eq hS (hv C hC).1, gasSupport_eq hS (hv D hD).1]
          using h C hC D hD hne
      · simpa only [gasSupport_eq hS (hv C hC).1, gasSupport_eq hS (hv D hD).1]
          using h C hC D hD hne
    by_cases hdis : pairwiseDisjoint S.support Γ
    · rw [ite_eq_left (And.intro hdis hv), ite_eq_left (hd.mpr hdis)]
      apply Finset.prod_congr rfl
      intro C hC
      simp [Selections.member, activity, (hv C hC).1, (hv C hC).2, base_test_iff (hv C hC).1]
    · rw [ite_eq_right (fun h => hdis h.1), ite_eq_right (fun h => hdis (hd.mp h))]
  · have hp : ¬ (∀ C ∈ Γ, S.IsBase C ∧ Disjoint (S.support C) B ∧
        T.Short u (S.graph T C) V) := fun ht => hv fun C hC =>
          ⟨(ht C hC).1, (ht C hC).2.1⟩
    simp [hv, activity, Finset.prod_ite_zero, hp]

private def tupleAllowed {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)
    (B : Finset G) (V : Config G n) (c : Tuple (Finset Λ)) : Prop :=
  (∀ i, S.IsBase (c.2 i)) ∧ Disjoint (S.tupleSupp c) B ∧ T.Short u (S.tupleGraphOf T c) V

private theorem tuple_allowed_iff {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)
    (B : Finset G) (V : Config G n) (c : Tuple (Finset Λ)) :
    tupleAllowed S T u B V c ↔ ∀ i, S.IsBase (c.2 i) ∧ Disjoint (S.support (c.2 i)) B ∧
      T.Short u (S.graph T (c.2 i)) V := by
  have hd : Disjoint (S.tupleSupp c) B ↔ ∀ i, Disjoint (S.support (c.2 i)) B := by
    simp [Selections.tupleSupp, tupleSupport, Finset.disjoint_biUnion_left]
  have ht : T.Short u (S.tupleGraphOf T c) V ↔ ∀ i, T.Short u (S.graph T (c.2 i)) V := by
    constructor
    · intro h i f hf
      exact h f (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf⟩)
    · intro h f hf
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
      exact h i f hi
  simp only [tupleAllowed, hd, ht, forall_and]

private theorem masked_tuple_eq {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    (B : Finset G) (V : Config G n) (c : Tuple (Finset Λ)) :
    ((factorialWeight c * ursell (tupleGraph (gasSupport S) c) : ℝ) : 𝕜) *
        (∏ i, activity S T u B V (c.2 i)) =
      if tupleAllowed S T u B V c then S.tupleWeight c V else 0 := by
  simp only [activity, Finset.prod_ite_zero, Finset.mem_univ, true_implies,
    ← tuple_allowed_iff S T u B V c]
  split
  · rename_i h
    have heq : gasSupport S ∘ c.2 = S.support ∘ c.2 :=
      funext fun i => gasSupport_eq hS (h.1 i)
    simp only [tupleGraph, heq, Selections.tupleWeight]
  · exact mul_zero _

private theorem absorb_power {X H : ℝ} (hX : 1 ≤ X) (hH : 0 ≤ H) (m : ℕ) :
    (X + H) ^ m ≤ X ^ m * ((m.factorial : ℝ) * Real.exp (1 + H)) := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ X + H) (show X + H ≤ X * (1 + H) by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) hH]) m
  rw [mul_pow] at h
  apply h.trans
  gcongr
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mp
    (Real.pow_div_factorial_le_exp (1 + H) (by positivity) m) |>.trans_eq (mul_comm _ _)

private theorem background_kp {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] [Fintype Λ]
    {n r m M : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u Q X ε D : ℝ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hu : 0 < u) (hX : 1 ≤ X)
    (hb : S.HasBounds T u r M Q X m a) (hQ : 1 ≤ Q)
    (hsize : ∀ P : Finset G, (P.card : ℝ) ≤ (D * (M : ℝ) ^ 2) * T.load M P)
    (hA : 0 < D * (M : ℝ) ^ 2)
    (hsite : SiteLe T M 3 S.supp a ε)
    (hsmall : (D * (M : ℝ) ^ 2) * (Q * X ^ m * (m.factorial * Real.exp 1) * ε) ≤ 1)
    (B : Finset G) (V : Config G n) :
    KP (gasSupport S) (fun C => ‖activity S T u B V C‖)
      (fun C => (gasSupport S C).card / (D * (M : ℝ) ^ 2)) := by
  let A := D * (M : ℝ) ^ 2
  let h := fun l => (T.load M (S.supp l) : ℝ)
  let κ := fun l => Real.exp (2 * h l) * a l
  let K := Q * X ^ m * ((m.factorial : ℝ) * Real.exp 1)
  have hκ l : 0 ≤ κ l := mul_nonneg (Real.exp_pos _).le (hb.nonneg l)
  have hK : 1 ≤ K := by
    have hf : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp (by norm_num)
    dsimp [K]
    calc
      1 = 1 * 1 * (1 * 1) := by ring
      _ ≤ Q * X ^ m * ((m.factorial : ℝ) * Real.exp 1) := by gcongr; exact one_le_pow₀ hX
  have hε : 0 ≤ ε := by simpa using hsite 0 ∅ (by simp)
  have hfirst : A * ε ≤ 1 := by
    apply le_trans _ hsmall
    change A * ε ≤ A * (K * ε)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε hK) hA.le
  have hcost (l : Λ) : (S.supp l).card / A ≤ h l :=
    (div_le_iff₀ hA).mpr (by simpa [A, h, mul_comm] using hsize (S.supp l))
  have hkp := kp_of_site S.supp κ A ε hκ hA hfirst (fun y => by
    apply le_trans _ (hsite y (Finset.univ.filter fun l => y ∈ S.supp l)
      (fun l hl => (Finset.mem_filter.mp hl).2))
    apply Finset.sum_le_sum
    intro l _
    change Real.exp (2 * h l) * a l * Real.exp ((S.supp l).card / A) ≤
      Real.exp (3 * h l) * a l
    rw [mul_right_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hcost l]))
      (hb.nonneg l))
  have hmajor (C : Finset Λ) (hv : S.IsBase C ∧ Disjoint (S.support C) B ∧
      T.Short u (S.graph T C) V) :
      ‖activity S T u B V C‖ * Real.exp ((gasSupport S C).card / A) ≤
        K * ∏ l ∈ C, κ l := by
    let H := ∑ l ∈ C, h l
    have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcard : ((gasSupport S C).card : ℝ) / A ≤ H := by
      rw [gasSupport_eq hS hv.1]
      apply (div_le_iff₀ hA).mpr
      calc
        ((S.support C).card : ℝ) ≤ ∑ l ∈ C, ((S.supp l).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le (s := C) (t := S.supp)
        _ ≤ ∑ l ∈ C, h l * A := Finset.sum_le_sum fun l _ => (div_le_iff₀ hA).mp (hcost l)
        _ = H * A := (Finset.sum_mul ..).symm
    obtain ⟨o, ho⟩ := support_nonempty_of_base hS hv.1
    have hw := short_value (hb.jet C hv.1 o ho) hu V hv.2.2
    have hp : 0 ≤ ∏ l ∈ C, a l := Finset.prod_nonneg fun l _ => hb.nonneg l
    rw [activity, ite_eq_left hv]
    calc
      _ ≤ Q * (X + H) ^ m * (∏ l ∈ C, a l) * Real.exp H := by gcongr
      _ ≤ Q * (X ^ m * ((m.factorial : ℝ) * Real.exp (1 + H))) *
          (∏ l ∈ C, a l) * Real.exp H := by gcongr; exact absorb_power hX hH m
      _ = K * ∏ l ∈ C, κ l := by
        simp only [κ, K, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
        rw [Real.exp_add 1 H, two_mul, Real.exp_add]
        ring
  apply kp_of_site (gasSupport S) _ A (K * ε) (fun _ => norm_nonneg _)
    hA hsmall
  intro y
  let W := fun C : Finset Λ => @ite ℝ (∃ l ∈ C, y ∈ S.supp l) (Classical.propDecidable _)
    ((spanningTreeCount ((overlapGraph S.supp).induce (C : Set Λ)) : ℝ) * ∏ l ∈ C, κ l) 0
  have hWnonneg (C) : 0 ≤ W C := by
    dsimp [W]
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ => hκ l)
    · exact le_rfl
  have htree := (Bg.TreeJoining.proof (fun p q => Disjoint (S.supp p) (S.supp q)) κ
    (fun p => (S.supp p).card / A) (fun _ _ => disjoint_comm) hkp
    (fun l => y ∈ S.supp l) Summable.of_finite).2.2
  have htree' : (∑ C, W C) ≤ ε := by
    simp only [tsum_fintype] at htree
    refine le_trans ?_ (htree.trans ?_)
    · apply Finset.sum_le_sum
      intro C _
      by_cases hf : ∃ l ∈ C, y ∈ S.supp l
      · simp only [W, overlapGraph, ite_eq_left hf, le_refl]
      · simp only [W, ite_eq_right hf, le_refl]
    have hbound := hsite y (Finset.univ.filter fun l => y ∈ S.supp l)
      (fun l hl => (Finset.mem_filter.mp hl).2)
    rw [Finset.sum_filter] at hbound
    apply le_trans _ hbound
    apply Finset.sum_le_sum
    intro l _
    by_cases hy : y ∈ S.supp l
    · simp only [ite_eq_left hy]
      rw [show κ l * Real.exp ((S.supp l).card / A) =
        Real.exp (2 * h l + (S.supp l).card / A) * a l by rw [Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hcost l]))
        (hb.nonneg l)
    · simp only [ite_eq_right hy, le_refl]
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ C, K * W C := by
      apply Finset.sum_le_sum
      intro C _
      by_cases hv : S.IsBase C ∧ Disjoint (S.support C) B ∧ T.Short u (S.graph T C) V
      · by_cases hy : y ∈ gasSupport S C
        · have hf : ∃ l ∈ C, y ∈ S.supp l := by
            rw [gasSupport_eq hS hv.1] at hy
            exact Finset.mem_biUnion.mp hy
          rw [ite_eq_left hy, show W C = _ from ite_eq_left hf]
          apply (hmajor C hv).trans
          have ht : 1 ≤ (spanningTreeCount
              ((overlapGraph S.supp).induce (C : Set Λ)) : ℝ) := by
            exact_mod_cast one_le_spanningTreeCount hv.1.1
          gcongr
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun l _ => hκ l) ht
        · rw [ite_eq_right hy]
          exact mul_nonneg (zero_le_one.trans hK) (hWnonneg C)
      · have hz : activity S T u B V C = 0 := ite_eq_right hv
        simp only [hz, norm_zero, zero_mul, ite_self]
        exact mul_nonneg (zero_le_one.trans hK) (hWnonneg C)
    _ = K * ∑ C, W C := (Finset.mul_sum ..).symm
    _ ≤ K * ε := mul_le_mul_of_nonneg_left htree' (zero_le_one.trans hK)

private theorem anchor_nonneg_and_total {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] [Fintype G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    (c : Tuple (Finset Λ)) :
    (∀ o, 0 ≤ S.tupleAnchor c o) ∧
      ∑ o, S.tupleAnchor c o = (if ∀ i, c.2 i = ∅ then 0 else 1) := by
  have ha l : ∑ o, S.anchor l o = 1 := by
    rw [← hS.anchor_sum l]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro o _ ho
    by_contra hn
    exact ho (hS.anchor_mem l o hn)
  let d := ∑ i, ((c.2 i).card : ℝ)
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨fun o => div_nonneg ?_ hd, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hS.anchor_nonneg l o
  · have hnum : ∑ o, ∑ i, ∑ l ∈ c.2 i, S.anchor l o = d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp [ha]
    change (∑ o, (∑ i, ∑ l ∈ c.2 i, S.anchor l o) / d) = _
    rw [← Finset.sum_div, hnum]
    by_cases h : ∀ i, c.2 i = ∅
    · simp [d, h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hd' : 0 < d := by
        have hi' : 0 < ((c.2 i).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hi
        exact hi'.trans_le (Finset.single_le_sum (fun j _ => Nat.cast_nonneg ((c.2 j).card))
          (Finset.mem_univ i))
      rw [div_self hd'.ne', ite_eq_right fun hh => hi.ne_empty (hh i)]

private theorem grouped_log {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] [Fintype G]
    {n : ℕ} {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ} (hS : S.IsLocal T u)
    (hu : 0 < u) (B : Finset G) (V : Config G n)
    (hs : Summable fun c : Tuple (Finset Λ) =>
      ‖if tupleAllowed S T u B V c then S.tupleWeight c V else 0‖) :
    -(∑ o, ∑ P, ∑ E, if Disjoint P B ∧ T.Short u E V then S.smoothOut T u o P E V else 0) =
      ∑' c : Tuple (Finset Λ), if tupleAllowed S T u B V c then S.tupleWeight c V else 0 := by
  let W := fun c : Tuple (Finset Λ) =>
    if tupleAllowed S T u B V c then S.tupleWeight c V else 0
  let F := fun o P E c =>
    if S.tupleSupp c = P ∧ S.tupleGraphOf T c = E then (S.tupleAnchor c o : 𝕜) * W c else 0
  have hF (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :
      (if Disjoint P B ∧ T.Short u E V then
        S.smoothSummand T (fun _ => True) o P E c V else 0) = F o P E c := by
    by_cases he : S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
    · obtain ⟨rfl, rfl⟩ := he
      by_cases hb : ∀ i, S.IsBase (c.2 i) <;>
        by_cases hm : Disjoint (S.tupleSupp c) B ∧ T.Short u (S.tupleGraphOf T c) V <;>
          simp [F, W, Selections.smoothSummand, tupleAllowed, hb, hm]
    · simp [F, Selections.smoothSummand, he]
  have hsum (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
      Summable (F o P E) := by
    apply Summable.of_norm
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_)
    obtain ⟨ha, hat⟩ := anchor_nonneg_and_total hS c
    have h1 : S.tupleAnchor c o ≤ 1 := by
      apply (Finset.single_le_sum (fun x _ => ha x) (Finset.mem_univ o)).trans
      rw [hat]
      split <;> norm_num
    by_cases he : S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
    · rw [show F o P E c = _ from ite_eq_left he, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (ha o)]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · simpa only [show F o P E c = _ from ite_eq_right he, norm_zero] using norm_nonneg (W c)
  have hgroup (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
      (if Disjoint P B ∧ T.Short u E V then S.smoothOut T u o P E V else 0) =
        -(∑' c, F o P E c) := by
    by_cases h : Disjoint P B ∧ T.Short u E V
    · have hdom f (hf : f ∈ E) := (h.2 f hf).trans_lt (by linarith : u < 4 * u)
      rw [ite_eq_left h, Selections.smoothOut, Selections.smoothPart, ite_eq_left hdom]
      congr 1
      exact tsum_congr fun c => (ite_eq_left h).symm.trans (hF o P E c)
    · rw [ite_eq_right h]
      have hz (c) : F o P E c = 0 := by simpa only [h, ite_false] using (hF o P E c).symm
      simp [hz]
  have collapse (c : Tuple (Finset Λ)) : (∑ o, ∑ P, ∑ E, F o P E c) = W c := by
    have hk (o : G) : (∑ P, ∑ E, F o P E c) = (S.tupleAnchor c o : 𝕜) * W c := by
      rw [Finset.sum_eq_single (S.tupleSupp c)]
      · rw [Finset.sum_eq_single (S.tupleGraphOf T c)]
        · simp [F]
        · intro E _ hE
          simp [F, Ne.symm hE]
        · simp
      · intro P _ hP
        simp [F, Ne.symm hP]
      · simp
    simp_rw [hk]
    rw [← Finset.sum_mul, ← RCLike.ofReal_sum]
    by_cases hw : tupleAllowed S T u B V c
    · have hne : ¬ ∀ i, c.2 i = ∅ := by
        intro he
        obtain ⟨⟨l, hl⟩⟩ := (hw.1 (0 : Fin (c.1 + 1))).1.nonempty
        simp [he] at hl
      rw [(anchor_nonneg_and_total hS c).2, ite_eq_right hne]
      simp
    · simp [W, hw]
  simp_rw [hgroup, Finset.sum_neg_distrib, neg_neg]
  have hE (o : G) (P : Finset G) : Summable (fun c => ∑ E, F o P E c) :=
    summable_sum (fun E _ => hsum o P E)
  have hP (o : G) : Summable (fun c => ∑ P, ∑ E, F o P E c) :=
    summable_sum (fun P _ => hE o P)
  simp_rw [← Summable.tsum_finsetSum (fun E _ => hsum _ _ E)]
  simp_rw [← Summable.tsum_finsetSum (fun P _ => hE _ P)]
  rw [← Summable.tsum_finsetSum (fun o _ => hP o)]
  exact tsum_congr collapse

theorem BackgroundGasIdentity.proof : BackgroundGasIdentity.Stmt := by
  obtain ⟨D, hD, hload⟩ := LoadSize.proof
  refine ⟨3, by norm_num, fun r m => ?_⟩
  let C := max D 1 * ((m.factorial : ℝ) * Real.exp 1)
  have hC : 1 ≤ C := by
    calc
      1 = 1 * (1 * 1) := by ring
      _ ≤ C := by
        dsimp only [C]
        gcongr
        · exact le_max_right _ _
        · exact_mod_cast Nat.factorial_pos m
        · exact Real.one_le_exp (by norm_num)
  refine ⟨C, m + 2, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ _ S T u M Q X ε a hS hu hM hMX hQ hb hsite hsmall B V
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hε : 0 ≤ ε := by simpa using hsite 0 ∅ (by simp)
  have hsize (P : Finset G) : (P.card : ℝ) ≤ (max D 1 * (M : ℝ) ^ 2) * T.load M P := by
    apply (hload G T M P hM).2.2.2.1.trans
    gcongr
    exact le_max_left _ _
  have hX : 1 ≤ X := hM'.trans hMX
  have hsmall' :
      (max D 1 * (M : ℝ) ^ 2) * (Q * X ^ m * (m.factorial * Real.exp 1) * ε) ≤ 1 := by
    apply le_trans _ hsmall
    rw [show C * Q * X ^ (m + 2) * ε = (max D 1 * X ^ 2) *
      (Q * X ^ m * (m.factorial * Real.exp 1) * ε) by dsimp [C]; rw [pow_add]; ring]
    gcongr
  have hkp := background_kp hS hu hX hb hQ hsize (by positivity) hsite hsmall' B V
  have hne (P : Finset Λ) : (gasSupport S P).Nonempty := by
    unfold gasSupport
    split
    · assumption
    · simp
  obtain ⟨hs, hgas⟩ := mayer_rclike _ _ _ _ hne hkp (fun _ => le_rfl)
  simp only [masked_tuple_eq hS B V] at hs hgas
  rw [gas_sum_eq hS B V, hgas, grouped_log hS hu B V hs]

end SigmaModel




