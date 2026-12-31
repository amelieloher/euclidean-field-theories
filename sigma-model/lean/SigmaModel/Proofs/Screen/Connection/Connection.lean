module

public import SigmaModel.Statements.Screen.Decay
public import SigmaModel.Proofs.Cluster.Chains.Paths
public import SigmaModel.Proofs.Cluster.Chains.Geometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Screening connection bound

`ScreenConnectionBound`, L6186–L6190.
The selected chains have exponentially summable probabilities. A chain length
cutoff follows from the distance of the two fine sites.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace ScreenConnection

private theorem connected_mono {V : Type*} {J K : Finset V} {ball : V → Finset V}
    (hJK : J ⊆ K) {x y : V} (h : screenConnected ball J x y) :
    screenConnected ball K x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨v, hv, hx, hy⟩ := hstep
      exact Relation.ReflTransGen.tail ih ⟨v, hJK hv, hx, hy⟩

private theorem measurable_connection {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    (J : Ω → Finset V) (ball : V → Finset V) (C D : Finset V)
    (hJ : ∀ K : Finset V, MeasurableSet {q | K ⊆ J q}) :
    MeasurableSet {q | screenConnects ball (J q) C D} := by
  classical
  have heq : {q | screenConnects ball (J q) C D} =
      ⋃ K : {K : Finset V // screenConnects ball K C D}, {q | K.val ⊆ J q} := by
    ext q
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨J q, h⟩, Finset.Subset.refl _⟩
    · intro h
      obtain ⟨K, hK⟩ := Set.mem_iUnion.mp h
      obtain ⟨x, hx, y, hy, hc⟩ := K.property
      exact ⟨x, hx, y, hy, connected_mono hK hc⟩
  rw [heq]
  exact MeasurableSet.iUnion fun K => hJ K.val

private abbrev StartChain {a b : ℕ} [NeZero a] [NeZero b] (x : Site a b) (m : ℕ) :=
  {c : Fin (m + 1) → Site a b // ∃ y, IsScreenChain screenUnitBall Finset.univ c x y}

private def startEvent {Ω : Type*} {a b : ℕ} [NeZero a] [NeZero b]
    (J : Ω → Finset (Site a b))
    (x : Site a b) (m : ℕ) : Set Ω :=
  ⋃ c : StartChain x m, {q | Finset.univ.image c.val ⊆ J q}

private theorem chain_probability_bound (m : ℕ) :
    (9 * 25 ^ m : ℝ≥0∞) * (1 / 50) ^ (m + 1) ≤ (1 / 2) ^ m := by
  have h50 : ENNReal.ofReal (1 / 50) = 1 / 50 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have he : (25 * (1 / 50) : ℝ≥0∞) = 1 / 2 := by
    rw [← h50, ← ENNReal.ofReal_ofNat 25, ← ENNReal.ofReal_mul (by norm_num), ← h2]
    congr 1
    norm_num
  have h9 : (9 * (1 / 50) : ℝ≥0∞) ≤ 1 := by
    rw [← h50, ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc
    _ = (9 * (1 / 50)) * (25 * (1 / 50)) ^ m := by
      rw [mul_pow, pow_succ]
      ac_rfl
    _ ≤ (1 : ℝ≥0∞) * (1 / 2) ^ m := by
      rw [he]
      gcongr
    _ = _ := one_mul _

private theorem startEvent_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : ℕ} [NeZero a] [NeZero b] (ha : 3 ≤ a) (hb : 3 ≤ b)
    (J : Ω → Finset (Site a b))
    (hJ : ∀ V : Finset (Site a b), μ {q | V ⊆ J q} ≤ (1 / 50 : ℝ≥0∞) ^ V.card)
    (x : Site a b) (m : ℕ) : μ (startEvent J x m) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  classical
  let : Fintype (StartChain x m) := Fintype.ofFinite _
  have hcard : Fintype.card (StartChain x m) ≤ 9 * 25 ^ m := by
    simpa only [Nat.card_eq_fintype_card, Nat.add_sub_cancel] using
      ScreenChainCount.proof a b ha hb x (m + 1) (Nat.succ_pos _)
  have hprob (c : StartChain x m) :
      μ {q | Finset.univ.image c.val ⊆ J q} ≤ (1 / 50 : ℝ≥0∞) ^ (m + 1) := by
    obtain ⟨y, hy⟩ := c.property
    have hc : (Finset.univ.image c.val).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hy.2.1, Finset.card_univ, Fintype.card_fin]
    simpa only [hc] using hJ (Finset.univ.image c.val)
  unfold startEvent
  calc
    _ ≤ ∑' c : StartChain x m, μ {q | Finset.univ.image c.val ⊆ J q} :=
      measure_iUnion_le _
    _ ≤ ∑' _ : StartChain x m, (1 / 50 : ℝ≥0∞) ^ (m + 1) :=
      ENNReal.tsum_le_tsum hprob
    _ = (Fintype.card (StartChain x m) : ℝ≥0∞) * (1 / 50) ^ (m + 1) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (9 * 25 ^ m : ℝ≥0∞) * (1 / 50) ^ (m + 1) := by
      gcongr
      exact_mod_cast hcard
    _ ≤ _ := chain_probability_bound m

private theorem geometric_sum (N : ℕ) :
    (∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ (N + j)) =
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
  have h2 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  simp_rw [← h2, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
  · simp_rw [pow_add]
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  · simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem cutoff_exponential (d S : ℕ) (hS : 0 < S) :
    let N := d / (4 * S) - 2
    8 * (1 / 2 : ℝ) ^ N ≤
      64 * Real.exp (-(Real.log 2 / 4) * (d : ℝ) / S) := by
  dsimp only
  let N := d / (4 * S) - 2
  have hdiv : d / (4 * S) < N + 3 := by omega
  have hd : d < (N + 3) * (4 * S) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp hdiv
  have hd' : (d : ℝ) < ((N : ℝ) + 3) * (4 * (S : ℝ)) := by exact_mod_cast hd
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hquot : (d : ℝ) / (4 * S) ≤ (N : ℝ) + 3 :=
    (div_le_iff₀ (by positivity)).mpr hd'.le
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hexp : - (N : ℝ) * Real.log 2 ≤
      3 * Real.log 2 - (Real.log 2 / 4) * (d : ℝ) / S := by
    have hm := mul_le_mul_of_nonneg_right hquot hlog
    rw [show (Real.log 2 / 4) * (d : ℝ) / S =
        (d : ℝ) / (4 * S) * Real.log 2 by ring]
    linarith
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  change 8 * (1 / 2 : ℝ) ^ N ≤ _
  rw [← hhalf, ← Real.exp_nat_mul]
  calc
    _ ≤ 8 * Real.exp (3 * Real.log 2 - (Real.log 2 / 4) * (d : ℝ) / S) := by
      gcongr
      linarith
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      have he : Real.exp (3 * Real.log 2) = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]
        norm_num
      rw [he]
      ring

private theorem corners_card {a b : ℕ} (v : Site a b) : (screenCorners v).card ≤ 4 := by
  unfold screenCorners
  calc
    _ ≤ ({v + (1, 0), v + (0, 1), v + (1, 1)} : Finset (Site a b)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ ({v + (0, 1), v + (1, 1)} : Finset (Site a b)).card + 2 := by
      have h := Finset.card_insert_le (v + (1, 0))
        ({v + (0, 1), v + (1, 1)} : Finset (Site a b))
      omega
    _ ≤ 4 := by
      have h := Finset.card_insert_le (v + (0, 1)) ({v + (1, 1)} : Finset (Site a b))
      rw [Finset.card_singleton] at h
      omega

private theorem startEvent_of_chain {Ω : Type*} {a b n m : ℕ} [NeZero a] [NeZero b]
    {J : Ω → Finset (Site a b)} {q : Ω} {v z : Site a b} {c : Fin m → Site a b}
    (hc : IsScreenChain screenUnitBall (J q) c v z) (he : n + 1 = m) :
    q ∈ startEvent J v n := by
  subst m
  have huniv : IsScreenChain screenUnitBall Finset.univ c v z := by
    exact ⟨hc.1, hc.2.1, fun _ => Finset.mem_univ _, hc.2.2.2⟩
  refine Set.mem_iUnion.mpr ⟨⟨c, z, huniv⟩, ?_⟩
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact hc.2.2.1 i

private theorem connection_subset {Ω : Type*} {a b t w S : ℕ}
    [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hT : ScreeningTorus a b S t w) (J : Ω → Finset (Site a b)) (o x y : Site t w) :
    let Cx := screenCorners (screenOwner a b o S x)
    let Cy := screenCorners (screenOwner a b o S y)
    let N := siteDist x y / (4 * S) - 2
    0 < N →
      {q | screenConnects screenUnitBall (J q) Cx Cy} ⊆
        ⋃ v ∈ Cx, ⋃ j : ℕ, startEvent J v (N + j) := by
  intro Cx Cy N hN q hq
  obtain ⟨v, hv, z, hz, hconn⟩ := hq
  have hgeom := (ScreenChainGeometry.proof a b t w S hT o).2.2 x y v z hv hz
  obtain ⟨hS, ha, hb, _, _⟩ := hT
  have hdiv {m : ℕ} (hm : siteMaxDist v z ≤ 2 * m) :
      siteDist x y / (4 * S) ≤ m + 1 := by
    have hd := (hgeom m hm).2
    have h := Nat.div_le_div_right (c := 4 * S) hd
    rw [show 4 * (m + 1) * S = (m + 1) * (4 * S) by ring,
      Nat.mul_div_cancel _ (by positivity)] at h
    exact h
  have hne : v ≠ z := by
    intro he
    subst z
    have hzero : siteMaxDist v v ≤ 2 * 0 := by simp [siteMaxDist]
    have hh := hdiv hzero
    dsimp [N] at hN
    omega
  have hreach := ScreenChainReach.proof a b (by omega) (by omega) (J q) v z
  obtain ⟨m, c, hc⟩ := hreach.1 hne hconn
  have hd := hdiv (hreach.2 m c hc)
  have hm := hc.1
  have hNm : N ≤ m - 1 := by dsimp [N]; omega
  let j := m - 1 - N
  have he : N + j + 1 = m := by dsimp [j]; omega
  refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩⟩
  exact startEvent_of_chain hc he

private theorem connection_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b t w S : ℕ}
    [NeZero a] [NeZero b] [NeZero t] [NeZero w] (hT : ScreeningTorus a b S t w)
    (J : Ω → Finset (Site a b))
    (hJ : ∀ V : Finset (Site a b), μ {q | V ⊆ J q} ≤ (1 / 50 : ℝ≥0∞) ^ V.card)
    (o x y : Site t w) :
    let Cx := screenCorners (screenOwner a b o S x)
    let Cy := screenCorners (screenOwner a b o S y)
    let N := siteDist x y / (4 * S) - 2
    μ {q | screenConnects screenUnitBall (J q) Cx Cy} ≤
      ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ N) := by
  intro Cx Cy N
  let A := {q | screenConnects screenUnitBall (J q) Cx Cy}
  change μ A ≤ _
  by_cases hN : N = 0
  · rw [hN]
    norm_num
    calc
      μ A ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by norm_num
  have hsub := connection_subset hT J o x y (Nat.pos_of_ne_zero hN)
  have ha : 3 ≤ a := by have := hT.2.1; omega
  have hb : 3 ≤ b := by have := hT.2.2.1; omega
  let E (v : Site a b) := ⋃ j : ℕ, startEvent J v (N + j)
  have hE (v : Site a b) : μ (E v) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
    calc
      _ ≤ ∑' j : ℕ, μ (startEvent J v (N + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ (N + j) :=
        ENNReal.tsum_le_tsum fun j => startEvent_bound μ ha hb J hJ v (N + j)
      _ = _ := geometric_sum N
  calc
    μ A ≤ μ (⋃ v ∈ Cx, E v) := measure_mono hsub
    _ ≤ ∑ v ∈ Cx, μ (E v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ Cx, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) :=
      Finset.sum_le_sum fun v _ => hE v
    _ = (Cx.card : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
      gcongr
      exact_mod_cast corners_card (screenOwner a b o S x)
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end ScreenConnection

open ScreenConnection in
theorem ScreenConnectionBound.proof : ScreenConnectionBound.Stmt := by
  refine ⟨64, Real.log 2 / 4, by norm_num, by positivity, ?_⟩
  intro Ω _ μ _ a b t w S _ _ _ _ hT J hJ o x y Cx Cy A
  refine ⟨measurable_connection J screenUnitBall Cx Cy (fun V => (hJ V).1), ?_⟩
  exact (connection_tail μ hT J (fun V => (hJ V).2) o x y).trans
    (ENNReal.ofReal_le_ofReal (cutoff_exponential (siteDist x y) S hT.1))

end SigmaModel
