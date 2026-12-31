module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Commutator
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Swaps
public import SigmaModel.Proofs.Bg.Sphere.Rotations.SymmetricBound
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# RotWordSymmetric

The mixed derivatives with the weights of L1074–L1078 bound ordered
derivatives at L3002 and L3269. The commutators are controlled by induction
on order.
-/

public section

namespace SigmaModel.Bg
namespace RotationWords

private theorem norm_le_of_norm_sum {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : α → E) (i : α) (B D : ℝ) (hB : 0 ≤ B)
    (hs : ‖∑ j, f j‖ ≤ B) (hd : ∀ j, ‖f i - f j‖ ≤ D) : ‖f i‖ ≤ B + D := by
  let d : ℝ := Fintype.card α
  have hd₁ : 1 ≤ d := by
    have : Nonempty α := ⟨i⟩
    change (1 : ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast Fintype.card_pos (α := α)
  have he : d • f i = (∑ j, f j) + ∑ j, (f i - f j) := by
    calc
      d • f i = ∑ _j : α, f i := by simp [d, Nat.cast_smul_eq_nsmul]
      _ = _ := by rw [Finset.sum_sub_distrib]; abel
  have hb : d * ‖f i‖ ≤ B + d * D := by
    rw [← Real.norm_of_nonneg (by linarith : 0 ≤ d), ← norm_smul, he]
    refine (norm_add_le _ _).trans (add_le_add hs ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hd j).trans_eq ?_)
    simp [d, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one hd₁)
  rw [mul_add]
  exact hb.trans (add_le_add (le_mul_of_one_le_left hB hd₁) le_rfl)

private theorem simultaneousBound_value {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n r : ℕ} (F : (ι → Amb n) → E) (q : ι → Amb n)
    (weight : ι → ℝ) (N : ℝ) (h : SimultaneousBound r F q weight N) : ‖F q‖ ≤ N := by
  have hh := h 0 (Nat.zero_le _) (fun j => j.elim0) (fun j => j.elim0)
  simpa [iteratedFDeriv_zero_apply, NormedSpace.exp_zero] using hh

private theorem ofFn_get_cast {α : Type*} {r : ℕ} (w : List α) (h : w.length = r) :
    List.ofFn (fun i : Fin r => w.get (i.cast h.symm)) = w := by
  subst r
  exact List.ofFn_get w

private theorem global_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (n : ℕ) (F : (ι → Amb n) → E) (q : ι → Amb n) (weight : ι → ℝ) (K N : ℝ),
        ContDiff ℝ r F → 1 ≤ K → (∀ x, 0 ≤ weight x ∧ weight x ≤ K) →
        SimultaneousBound r F q weight N →
        ∀ w : List (Letter ι n), w.length = r →
          (∀ c ∈ w, SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1) → ‖rotWord w F q‖ ≤ C * K ^ r * N := by
  induction r with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro ι E _ _ _ _ n F q weight K N _ _ _ h w hw _
    obtain rfl := List.length_eq_zero_iff.mp hw
    simpa only [pow_zero, one_mul, rotWord] using simultaneousBound_value F q weight N h
  | succ r ih =>
    obtain ⟨C, hC, hLower⟩ := ih
    obtain ⟨k, hk⟩ := exists_uniform_swapChain (r + 1)
    let m := r + 1
    refine ⟨(m : ℝ) ^ m + (k : ℝ) * 2 * C, by positivity, ?_⟩
    intro ι E _ _ _ _ n F q weight K N hF hK hweight h w hw hword
    let c (i : Fin m) : Letter ι n := w.get (i.cast hw.symm)
    have he : List.ofFn c = w := ofFn_get_cast w hw
    have hc (i : Fin m) := hword (c i) (List.get_mem w _)
    have hN := (norm_nonneg (F q)).trans (simultaneousBound_value F q weight N h)
    have hK₀ : 0 ≤ K := by linarith
    let D := C * K ^ r * N
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hL : ∀ l : List (Letter ι n), l.length = r →
        (∀ a ∈ l, SpinSkew a.2 ∧ ‖a.2‖ ≤ weight a.1) → ‖rotWord l F q‖ ≤ D :=
      hLower n F q weight K N (hF.of_le (by simp)) hK hweight
        (fun j hj => h j (hj.trans (Nat.le_succ r)))
    let T := fun l : List (Fin m) => rotWord (l.map c) F q
    have hT (σ : Equiv.Perm (Fin m)) : T (List.ofFn σ) = rotWord (List.ofFn (c ∘ σ)) F q :=
      congrArg (fun z => rotWord z F q) List.map_ofFn
    have hstep (p : List (Fin m)) (i j : Fin m) (s : List (Fin m))
        (hlen : (p ++ i :: j :: s).length = m) :
        ‖T (p ++ i :: j :: s) - T (p ++ j :: i :: s)‖ ≤ 2 * K * D := by
      simp only [T, List.map_append, List.map_cons]
      exact swap_rotation_bound r (p.map c) (s.map c) (c i) (c j) F q hF
        (by simpa using hlen) weight K D hK hweight hD
        (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact hc i)
        (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact hc i)
        (hc i) (hc j) hL
    have hdiff (σ : Equiv.Perm (Fin m)) :
        ‖T (List.ofFn id) - T (List.ofFn σ)‖ ≤ (k : ℝ) * (2 * K * D) := by
      obtain ⟨j, hj, hpath⟩ := hk σ
      exact (hpath.norm_sub_le T (2 * K * D) (List.length_ofFn (f := id)) hstep).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))
    let f := fun σ : Equiv.Perm (Fin m) => T (List.ofFn σ)
    have hb : ‖∑ σ, f σ‖ ≤ (m : ℝ) ^ m * N := by
      simpa only [f, hT] using norm_sum_rotation_orders (Nat.succ_pos r) c F q weight N hF h
        (fun x => (hweight x).1) hc
    have hbd := norm_le_of_norm_sum f (Equiv.refl _) _ _ (by positivity) hb hdiff
    have h0 : f (Equiv.refl (Fin m)) = rotWord w F q := by
      rw [show f (Equiv.refl (Fin m)) = T (List.ofFn id) from rfl]
      simpa only [T, List.map_ofFn, Function.comp_id] using congrArg (fun l => rotWord l F q) he
    rw [h0] at hbd
    refine hbd.trans ?_
    have hpow : 1 ≤ K ^ m := one_le_pow₀ hK
    calc
      _ ≤ (m : ℝ) ^ m * (K ^ m * N) + (k : ℝ) * (2 * K * D) := by
        gcongr
        exact le_mul_of_one_le_left hN hpow
      _ = _ := by dsimp [D, m]; rw [pow_succ K r]; ring

private theorem exists_global_test {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {F : V → E} {q : V} (hF : ContDiffAt ℝ r F q) :
    ∃ G : V → E, ContDiff ℝ r G ∧ G =ᶠ[nhds q] F := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF.eventually (by simp))
  let b : ContDiffBump q := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y • F y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Metric.ball q δ
    · exact b.contDiff.contDiffAt.smul (hball y hy)
    · have hy' : y ∈ (Metric.closedBall q b.rOut)ᶜ := by
        have ht : δ ≤ dist y q := not_lt.mp hy
        exact fun hz => (not_le_of_gt (show δ / 2 < dist y q by linarith)) hz
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
      have hb : b z = 0 := b.zero_of_le_dist (le_of_not_ge hz)
      rw [hb, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [show b y = (1 : ℝ) from hy, one_smul]

private theorem simultaneousBound_congr {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n r : ℕ} {F G : (ι → Amb n) → E} {q : ι → Amb n}
    (he : G =ᶠ[nhds q] F) (weight : ι → ℝ) (N : ℝ)
    (h : SimultaneousBound r F q weight N) : SimultaneousBound r G q weight N := by
  intro m hm A hA
  let P (z : Fin m → ℝ) (x : ι) := NormedSpace.exp (∑ j, z j • A j x) (q x)
  have hP : Continuous P := by
    apply continuous_pi
    intro x
    have hexp : Continuous (NormedSpace.exp : (Amb n →L[ℝ] Amb n) → Amb n →L[ℝ] Amb n) :=
      continuous_iff_continuousAt.mpr fun B =>
        (NormedSpace.exp_analytic (𝕂 := ℝ) B).continuousAt
    exact (hexp.comp (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).smul continuous_const)).clm_apply continuous_const
  have hP0 : P 0 = q := by
    funext x
    have hz : (∑ j, (0 : ℝ) • A j x) = 0 :=
      Finset.sum_eq_zero fun j _ => zero_smul ℝ (A j x)
    change NormedSpace.exp (∑ j, (0 : ℝ) • A j x) (q x) = q x
    rw [hz, NormedSpace.exp_zero]
    rfl
  have ht : Filter.Tendsto P (nhds 0) (nhds q) := hP0 ▸ hP.continuousAt
  have hd := ((he.comp_tendsto ht).iteratedFDeriv ℝ m).eq_of_nhds
  change ‖iteratedFDeriv ℝ m (G ∘ P) 0 (fun j => Pi.single j 1)‖ ≤ N
  rw [hd]
  exact h m hm A hA

end RotationWords

open RotationWords

theorem RotWordSymmetric.proof : RotWordSymmetric.Stmt := by
  intro r
  obtain ⟨C, hC, hbound⟩ := global_bound r
  refine ⟨C, hC, ?_⟩
  intro ι E _ _ _ _ n F q weight K N hF hK hweight h w hw hword
  obtain ⟨G, hG, he⟩ := exists_global_test hF
  rw [← (rotWord_congr w he).eq_of_nhds]
  exact hbound n G q weight K N hG hK hweight
    (simultaneousBound_congr he weight N h) w hw hword

end SigmaModel.Bg
