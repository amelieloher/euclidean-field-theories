module

public import SigmaModel.Proofs.Gap.OverlapStrip.Match
public import SigmaModel.Proofs.Gap.OverlapStrip.Reveal
import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
import SigmaModel.Proofs.Gap.MatchProduct.Proof
import SigmaModel.Proofs.Gap.TaperPieces.Proof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # GapOverlapStrip, matching of the tapered strip (P2:L6072–6083). -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel

open Gap GapRatioUpgrade

namespace GapOverlapStrip

private theorem width_threshold {A : ℝ} (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h ≤ N, ∀ u r : ℕ,
      (u : ℝ) ≤ A*Real.log (2+(h:ℝ)) → (r : ℝ) ≤ (h:ℝ)^(1/16:ℝ) →
      u+r ≤ ⌈(N:ℝ)^(1/4:ℝ)⌉₊ := by
  let e : ℝ := 1/16
  let K : ℝ := A*((3:ℝ)^e/e)+1
  have he : 0 < e := by norm_num [e]
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0:ℝ) < 3/16 by norm_num)).eventually_ge_atTop K)
  refine ⟨max 1 ⌈R⌉₊, fun N hN h hh u r hu hr => ?_⟩
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hNp : (0:ℝ) < N := by linarith
  have hhN : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hs : 2+(h:ℝ) ≤ 3*(N:ℝ) := by linarith
  have hpow : (2+(h:ℝ))^e ≤ (3:ℝ)^e*(N:ℝ)^e := by
    rw [← Real.mul_rpow (by norm_num) hNp.le]
    exact Real.rpow_le_rpow (by positivity) hs he.le
  have hu' : (u:ℝ) ≤ A*((3:ℝ)^e/e)*(N:ℝ)^e := by
    calc
      _ ≤ A*((2+(h:ℝ))^e/e) := hu.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) he) hA.le)
      _ ≤ A*(((3:ℝ)^e*(N:ℝ)^e)/e) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow he.le) hA.le
      _ = _ := by ring
  have hr' : (r:ℝ) ≤ (N:ℝ)^e := hr.trans (Real.rpow_le_rpow (by positivity) hhN he.le)
  have hscale : K ≤ (N:ℝ)^(3/16:ℝ) :=
    hR _ ((Nat.le_ceil R).trans (by exact_mod_cast (le_max_right _ _).trans hN))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    (u:ℝ)+(r:ℝ) ≤ K*(N:ℝ)^e := by dsimp [K]; linarith
    _ ≤ (N:ℝ)^(3/16:ℝ)*(N:ℝ)^e :=
      mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hNp.le _)
    _ = (N:ℝ)^(1/4:ℝ) := by rw [← Real.rpow_add hNp]; norm_num [e]

/-- Geometry and scale of a piece to which the annular ratio estimate applies. -/
private structure Padding {h : ℕ} (p : Pieces h) (A : ℝ) (B i : ℕ) : Prop where
  radius_pos : 1 ≤ p.radius i
  normal_room : p.halfWidth i+p.radius i ≤ B
  left_room : p.radius i ≤ p.row i
  right_room : p.row i+p.length i+p.radius i ≤ h
  period_room : p.length i+4*p.radius i ≤ h
  scale : (p.length i:ℝ) ≤ A*(p.radius i:ℝ)^16
  width_le : 2*p.halfWidth i+1 ≤ p.length i
  earlier : ∀ j < i, p.row j+p.length j+p.radius i ≤ p.row i ∨
    p.row i+p.length i+p.radius i ≤ p.row j

private theorem reveal_free {w : ℕ} [NeZero w] (G : Trial w) (p : Pieces G.h) (o : Bool)
    (hu : ∀ j < p.count, p.halfWidth j ≤ G.B) {i : ℕ} (hi : i < 2*p.count) :
    Disjoint (G.reveal p i) (G.prescribed o ∪ (Finset.range i).biUnion (G.reveal p)) := by
  apply Finset.disjoint_union_right.mpr
  refine ⟨(G.reveals_free p hi o hu).symm, ?_⟩
  apply (Finset.disjoint_biUnion_right _ _ _).mpr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact G.reveals_disjoint p hi (hj'.trans hi) (Nat.ne_of_gt hj') hu

private theorem reveal_logRatio {X : Type} [MeasurableSpace X]
    {v : VertexLaw X} {C A R K : ℝ} (hd : DensityFacts v C)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hK : max (2*C*A) R ≤ K)
    (ratio : ∀ r : ℕ, 1 ≤ r → ∀ D : Rectangle v.w, D.valid →
      D.longest+4*r ≤ v.w → (D.longest:ℝ) ≤ A*(r:ℝ)^(16:ℝ) →
      ∀ S T : v.Sites, S ⊆ D.sites → Disjoint T (D.expand r).sites →
        ∀ z, |v.logRatio S T z| ≤ R*(r:ℝ)^(-1:ℝ))
    (G : Trial v.w) (p : Pieces G.h) (o : Bool)
    (hu : ∀ j < p.count, p.halfWidth j ≤ G.B)
    (hp : ∀ j < p.count, (p.halfWidth j = 0 ∧ (p.length j:ℝ) ≤ A) ∨ Padding p A G.B j)
    {i : ℕ} (hi : i < 2*p.count) (z : v.Array) :
    let P := G.prescribed o ∪ (Finset.range i).biUnion (G.reveal p)
    |v.logRatio (G.reveal p i) P z| ≤ K := by
  classical
  intro P
  have hST := reveal_free G p o hu hi
  have habs := hd.abs_ratio_le (G.reveal p i) P hST z
  have hRK := (le_max_right _ _).trans hK
  by_cases hactive : G.active (Trial.second p i)
  · let b := Trial.second p i
    let j := Trial.rowIndex p i
    have hj := Trial.rowIndex_lt p hi
    let D := G.pieceBox p b j
    have hreveal : G.reveal p i = D.sites := G.reveal_eq p hactive
    rcases hp j hj with ⟨hzero, hlen⟩ | pad
    · have hcard : D.sites.card ≤ p.length j := by
        simpa [hzero] using G.pieceBox_card_le p b j
      rw [hreveal] at habs ⊢
      exact habs.trans ((mul_le_mul_of_nonneg_left
        ((by exact_mod_cast hcard : (D.sites.card:ℝ) ≤ p.length j).trans hlen)
        (by positivity)).trans ((le_max_left _ _).trans hK))
    · have hlong : D.longest = p.length j := by
        rw [G.pieceBox_longest p b j, max_eq_right pad.width_le]
      have hperiod : D.longest+4*p.radius j ≤ v.w := by
        rw [hlong]
        exact pad.period_room.trans (G.lengths.2.1.trans G.lengths.2.2.2)
      have hvalid := G.pieceBox_valid p b j (p.fits j hj).1 ((Nat.le_add_right _ _).trans hperiod)
      have hscale : (D.longest:ℝ) ≤ A*(p.radius j:ℝ)^(16:ℝ) := by
        rw [hlong, show (16:ℝ) = (16:ℕ) by norm_num, Real.rpow_natCast]
        exact pad.scale
      have hfree : Disjoint P (D.expand (p.radius j)).sites := by
        apply Finset.disjoint_union_left.mpr
        refine ⟨G.expanded_free p hactive o pad.left_room pad.right_room pad.normal_room, ?_⟩
        exact (Finset.disjoint_biUnion_left _ _ _).mpr fun k hk =>
          G.expanded_disjoint_earlier p (Finset.mem_range.mp hk) hi hactive hu pad.left_room
            pad.right_room pad.normal_room pad.earlier
      rw [hreveal]
      exact (ratio _ pad.radius_pos D hvalid hperiod hscale _ _ (fun _ hx => hx) hfree z).trans
        ((mul_le_of_le_one_right hR (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast pad.radius_pos) (by norm_num))).trans hRK)
  · rw [G.reveal_empty p hactive] at habs ⊢
    simpa using habs.trans (by simpa using hR.trans hRK)

private theorem product_bound {K A L s : ℝ} {m : ℕ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hm : (m:ℝ) ≤ A*s) (hL : 4*K*A ≤ L) :
    Real.exp (-L*s) ≤ ∏ _i ∈ Finset.range (2*m), Real.exp (-(2*K)) := by
  rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  calc
    -L*s ≤ -(4*K*A)*s := by linarith [mul_le_mul_of_nonneg_right hL hs]
    _ ≤ (2*(m:ℝ)) * -(2*K) := by
      linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*K by positivity)]

end GapOverlapStrip

open GapOverlapStrip

/-- Matching of the tapered strip, P2:L6072–6083. Each reveal uses a uniform bound on
the log ratio at exponent 16, including those with a bounded transverse length. -/
theorem GapOverlapStrip.proof_of (ratio : GapRatio.Stmt) :
    GapOverlapStrip.Stmt := by
  classical
  intro X _ _ F hreg hsel d hd
  have hregular := hreg
  obtain ⟨C,c,hC,hc,hinc⟩ := hregular
  obtain ⟨A,hA,htaper⟩ := GapTaperPieces.proof d hd 1
  let A' := max 1 A
  have hAA' : A ≤ A' := le_max_right _ _
  obtain ⟨R,hR,hratio⟩ := ratio X F hreg hsel 16 (by norm_num) A' 1 (le_max_left _ _) le_rfl
  let K := max (2*C*A') R
  have hK : 0 ≤ K := hR.le.trans (le_max_right _ _)
  let L := max A (4*K*A)
  have hAL : A ≤ L := le_max_left _ _
  obtain ⟨N₀,hwidth⟩ := width_threshold hA
  refine ⟨L,hA.trans_le hAL,N₀,?_⟩
  intro j v D axis k k' hN B h hlegal o ends P E
  let G : Trial v.w := ⟨D,axis,k,k',B,hlegal⟩
  have hh : h ≤ D.longest := G.lengths.2.1.trans_eq G.lengths.2.2.1
  obtain ⟨m,a,n,U,r,hm,hfit,hcover,hsum⟩ := htaper h G.lengths.1
  let p : Pieces G.h := ⟨m,a,n,U,r,fun i hi => ⟨(hfit i hi).1,(hfit i hi).2.1⟩,hcover⟩
  have hu : ∀ i < p.count, p.halfWidth i ≤ G.B := by
    intro i hi
    exact (Nat.le_add_right _ 0).trans
      (hwidth D.longest hN h hh (U i) 0 (hfit i hi).2.2.1
        (by simpa only [Nat.cast_zero] using Real.rpow_nonneg (Nat.cast_nonneg h) (1/16)))
  have hp : ∀ i < p.count, (p.halfWidth i = 0 ∧ (p.length i:ℝ) ≤ A') ∨ Padding p A' G.B i := by
    intro i hi
    rcases (hfit i hi).2.2.2 with ⟨hzero,hlen⟩ |
      ⟨_,hrpos,hrpow,hrleft,hrright,hperiod,hscale,hshort,hbefore⟩
    · exact Or.inl ⟨hzero, hlen.trans hAA'⟩
    · exact Or.inr ⟨hrpos, hwidth D.longest hN h hh (U i) (r i) (hfit i hi).2.2.1 hrpow,
        hrleft,hrright,hperiod,hscale.trans (mul_le_mul_of_nonneg_right hAA' (by positivity)),
        hshort,hbefore⟩
  let u := p.widthAt
  let s := Real.sqrt (Real.log (2+(h:ℝ)))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨u,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,hl,hr⟩ := (p.covers y hy).exists
    have he := p.widthAt_eq hi (show y ∈ p.rows i from Finset.mem_Ico.mpr ⟨hl,hr⟩)
    change p.widthAt y ≤ G.B ∧ (p.widthAt y:ℝ) ≤ L*Real.log (2+(h:ℝ))
    rw [he]
    refine ⟨hu i hi, (hfit i hi).2.2.1.trans (mul_le_mul_of_nonneg_right hAL ?_)⟩
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
  · change (∑ y ∈ Finset.range h, Real.exp (-d*p.widthAt y)) ≤ L*s
    rw [p.sum_widthAt (fun t => Real.exp (-d*t))]
    exact hsum.trans (mul_le_mul_of_nonneg_right hAL hs)
  · intro q q' _
    change Bg.tv (marginal (v.given (G.prescribed o) q) (G.rect.tapered G.axis G.k G.k' G.B u))
      (marginal (v.given (G.prescribed o) q') (G.rect.tapered G.axis G.k G.k' G.B u)) ≤
        ENNReal.ofReal (1-Real.exp (-L*s))
    rw [← G.all_reveals p]
    have hv := (hinc j).2.1
    have hdens := densityFacts GapConditionalDensity.proof hC hc hv
    have hprod := GapMatchProduct.proof X v C c hC hc hv (2*p.count) (G.prescribed o)
      (G.reveal p) (fun _ => Real.exp (-(2*K)))
      (fun i hi => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith),
        G.reveals_free p hi o hu⟩)
      (fun _ hi _ hj hne => G.reveals_disjoint p hi hj hne hu) q q'
      (fun i hi z z' _ _ _ => tv_le_of_logRatio hdens hK (reveal_free G p o hu hi)
        (reveal_logRatio hdens hC.le hR.le le_rfl (hratio j) G p o hu hp hi) z z')
    have hpL : 4*K*A ≤ L := le_max_right _ _
    have hb := product_bound hK hs hm hpL
    exact hprod.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left hb _))

end SigmaModel
