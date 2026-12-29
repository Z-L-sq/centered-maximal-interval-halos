import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
An independent check of the level-1/3 problem. Intervals of the input are
left-open and right-closed, including empty intervals for padding.
Changing finitely many endpoints does not change the averages.
All volumes in this development are actual Lebesgue volumes on the real line.
-/
open Set MeasureTheory

namespace ThreeHalo

noncomputable section

abbrev len (S : Set ℝ) : ℝ := volume.real S

def avgs (S : Set ℝ) (x : ℝ) : Set ℝ :=
  {q | ∃ r : ℝ, 0 < r ∧ q = len (S ∩ Ioc (x-r) (x+r)) / (2*r)}

def halo (S : Set ℝ) : Set ℝ := {x | (1:ℝ)/3 ≤ sSup (avgs S x)}

def three (l d e f g h : ℝ) : Set ℝ := Ioc l d ∪ Ioc e f ∪ Ioc g h

lemma three_finite (l d e f g h : ℝ) : volume (three l d e f g h) < ⊤ :=
  measure_union_lt_top (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
    measure_Ioc_lt_top

lemma three_len {l d e f g h : ℝ}
    (a : l ≤ d) (p : d ≤ e) (b : e ≤ f) (q : f ≤ g) (c : g ≤ h) :
    len (three l d e f g h) = (d-l)+(f-e)+(h-g) := by
  have hd : Disjoint (Ioc l d) (Ioc e f) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => (not_lt_of_ge (hx.2.trans p)) hy.1
  have hd' : Disjoint (Ioc l d ∪ Ioc e f) (Ioc g h) := by
    rw [Set.disjoint_left]
    rintro x (hx|hx) hy
    · exact (not_lt_of_ge (hx.2.trans (p.trans (b.trans q)))) hy.1
    · exact (not_lt_of_ge (hx.2.trans q)) hy.1
  unfold len three
  rw [measureReal_union hd' measurableSet_Ioc
        (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne measure_Ioc_lt_top.ne,
      measureReal_union hd measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
      Real.volume_real_Ioc_of_le a, Real.volume_real_Ioc_of_le b, Real.volume_real_Ioc_of_le c]

lemma avgs_bdd (S : Set ℝ) (x : ℝ) : BddAbove (avgs S x) := by
  refine ⟨1, ?_⟩
  rintro y ⟨r,hr,rfl⟩
  have z : len (S ∩ Ioc (x-r) (x+r)) ≤ len (Ioc (x-r) (x+r)) :=
    measureReal_mono inter_subset_right measure_Ioc_lt_top.ne
  unfold len at *
  rw [Real.volume_real_Ioc_of_le (by linarith)] at z
  exact (div_le_iff₀ (by linarith : 0 < 2*r)).2 (by linarith)

lemma of_radius {S : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (hw : 2*r ≤ 3 * len (S ∩ Ioc (x-r) (x+r))) : x ∈ halo S := by
  have av : len (S ∩ Ioc (x-r) (x+r)) / (2*r) ∈ avgs S x := ⟨r,hr,rfl⟩
  refine le_trans ?_ (le_csSup (avgs_bdd S x) av)
  exact (le_div_iff₀ (by linarith : 0 < 2*r)).2 (by linarith)

/-- A strictly negative uniform bound B on 3w-2r when the window
has positive mass forces the supremum below 1/3. No attainment assumption. -/
lemma sup_bound {S : Set ℝ} {x B : ℝ} (hs : volume S < ⊤) (hx : x ∈ halo S)
    (hb : ∀ r : ℝ, 0 < r → 0 < len (S ∩ Ioc (x-r) (x+r)) →
      3*len (S ∩ Ioc (x-r) (x+r)) - 2*r ≤ B) : 0 ≤ B := by
  by_contra! hB
  have hn : 0 ≤ len S := measureReal_nonneg
  have hp : 0 < 3 * len S - B := by linarith
  have hne : (avgs S x).Nonempty := ⟨_,1,by norm_num,rfl⟩
  have hq : sSup (avgs S x) ≤ len S / (3*len S-B) := by
    apply csSup_le hne
    rintro _ ⟨r,hr,rfl⟩
    let w := len (S ∩ Ioc (x-r) (x+r))
    have hwt : w ≤ len S := measureReal_mono inter_subset_left hs.ne
    by_cases hw : 0 < w
    · have haux : 3*w - 2*r ≤ B := hb r hr hw
      change w / (2*r) ≤ _
      apply (div_le_div_iff₀ (by linarith : 0 < 2*r) hp).2
      nlinarith only [mul_le_mul_of_nonneg_right haux hn,
        mul_le_mul_of_nonpos_right hwt hB.le]
    · have hzero : w = 0 := le_antisymm (not_lt.mp hw) measureReal_nonneg
      change w / (2*r) ≤ _
      rw [hzero,zero_div]
      exact div_nonneg hn hp.le
  have hs' : (1:ℝ)/3 ≤ sSup (avgs S x) := hx
  have ht := (le_div_iff₀ hp).mp (hs'.trans hq)
  linarith

/-- For a block extending from l to d with black mass m, a center is
allowed exactly when both slack terms are nonnegative. -/
def slack (l d m x : ℝ) : ℝ := min (3*m-2*(x-l)) (3*m-2*(d-x))

def candidates (l d e f g h : ℝ) : Set ℝ :=
  {x | 0 ≤ slack l d (d-l) x ∨ 0 ≤ slack e f (f-e) x ∨ 0 ≤ slack g h (h-g) x ∨
       0 ≤ slack l f (d-l+(f-e)) x ∨ 0 ≤ slack e h (f-e+(h-g)) x ∨
       0 ≤ slack l h (d-l+(f-e)+(h-g)) x}

def piece (l d x r : ℝ) := len (Ioc l d ∩ Ioc (x-r) (x+r))

lemma piece_bounds {l d : ℝ} (hl : l ≤ d) (x r : ℝ) :
    0 ≤ piece l d x r ∧ piece l d x r ≤ d-l ∧
    (0 < piece l d x r → piece l d x r ≤ d-(x-r) ∧ piece l d x r ≤ (x+r)-l) := by
  unfold piece len
  rw [Set.Ioc_inter_Ioc, Real.volume_real_Ioc]
  have h1 := min_le_left d (x+r)
  have h2 := min_le_right d (x+r)
  have h3 := le_max_left l (x-r)
  have h4 := le_max_right l (x-r)
  refine ⟨le_max_right _ _, max_le (by linarith) (by linarith), ?_⟩
  intro H
  rw [max_eq_left (by exact le_of_lt ((lt_max_iff.mp H).resolve_right (lt_irrefl _)))]
  constructor <;> linarith

lemma block_bound {x r l d m w : ℝ}
    (hs : w ≤ m) (ha : w ≤ m+l-(x-r)) (hb : w ≤ m+(x+r)-d) :
    3*w-2*r ≤ slack l d m x := by
  exact le_min (by linarith) (by linarith)

lemma halo_candidates {l d e f g h : ℝ}
    (a : l ≤ d) (b : e ≤ f) (c : g ≤ h) :
    halo (three l d e f g h) ⊆ candidates l d e f g h := by
  intro x hx
  let B := max (slack l d (d-l) x) (max (slack e f (f-e) x) (max (slack g h (h-g) x)
    (max (slack l f (d-l+(f-e)) x) (max (slack e h (f-e+(h-g)) x)
    (slack l h (d-l+(f-e)+(h-g)) x)))))
  have hB : 0 ≤ B := by
    apply sup_bound (three_finite ..) hx
    intro r _ hw
    let W := Ioc (x-r) (x+r)
    let w := len (three l d e f g h ∩ W)
    have hw' : 0 < w := hw
    have H : w ≤ piece l d x r + piece e f x r + piece g h x r := by
      unfold w piece three len
      rw [union_inter_distrib_right,union_inter_distrib_right]
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (le_refl _))
    obtain ⟨ha,ua,pa⟩ := piece_bounds a x r
    obtain ⟨hb,ub,pb⟩ := piece_bounds b x r
    obtain ⟨hc,uc,pc⟩ := piece_bounds c x r
    change 3*w-2*r ≤ B
    simp only [B, le_max_iff]
    by_cases za : 0 < piece l d x r
    · obtain ⟨al,ar⟩ := pa za
      by_cases zc : 0 < piece g h x r
      · obtain ⟨cl,cr⟩ := pc zc
        right; right; right; right; right
        apply block_bound <;> linarith
      · by_cases zb : 0 < piece e f x r
        · obtain ⟨bl,br⟩ := pb zb
          right; right; right; left
          apply block_bound <;> linarith
        · left
          apply block_bound <;> linarith
    · by_cases zb : 0 < piece e f x r
      · obtain ⟨bl,br⟩ := pb zb
        by_cases zc : 0 < piece g h x r
        · obtain ⟨cl,cr⟩ := pc zc
          right; right; right; right; left
          apply block_bound <;> linarith
        · right; left
          apply block_bound <;> linarith
      · have zc : 0 < piece g h x r := by linarith
        obtain ⟨cl,cr⟩ := pc zc
        right; right; left
        apply block_bound <;> linarith
  simp only [B, le_max_iff] at hB
  exact hB

end
end ThreeHalo

open Set MeasureTheory
namespace ThreeHalo
noncomputable section

/-- The origin s is the right edge of the first single-component halo.
The numbers u and v are signed distances between consecutive single halos. -/
def fan (s a b c u v : ℝ) : Set ℝ :=
  Icc (s-2*a) s ∪ (Icc (s+u) (s+u+2*b) ∪
  (Icc (s+u+2*b+v) (s+u+2*b+v+2*c) ∪
  (Icc (s+u-3*a/2) (s+3*b/2) ∪
  (Icc (s+u+2*b+v-3*b/2) (s+u+2*b+3*c/2) ∪
   Icc (s+u+2*b+v-3*(a+b)/2) (s+3*(b+c)/2)))))

def pairFan (s a b u : ℝ) : Set ℝ :=
  Icc (s-2*a) s ∪ (Icc (s+u) (s+u+2*b) ∪ Icc (s+u-3*a/2) (s+3*b/2))

lemma fan_finite (s a b c u v : ℝ) : volume (fan s a b c u v) < ⊤ := by
  unfold fan
  repeat' first | exact measure_Icc_lt_top | apply measure_union_lt_top

lemma pair_finite (s a b u : ℝ) : volume (pairFan s a b u) < ⊤ :=
  measure_union_lt_top measure_Icc_lt_top
    (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top)

lemma to_fan (l d e f g h : ℝ) :
    candidates l d e f g h ⊆
      fan (d+(d-l)/2) (d-l) (f-e) (h-g)
         (e-d-((d-l)+(f-e))/2) (g-f-((f-e)+(h-g))/2) := by
  intro x hx
  simp only [candidates, mem_setOf, slack, le_min_iff] at hx
  simp only [fan, mem_union, mem_Icc]
  rcases hx with h1|h2|h3|h4|h5|h6
  · left; constructor <;> linarith [h1.1,h1.2]
  · right; left; constructor <;> linarith [h2.1,h2.2]
  · right; right; left; constructor <;> linarith [h3.1,h3.2]
  · right; right; right; left; constructor <;> linarith [h4.1,h4.2]
  · right; right; right; right; left; constructor <;> linarith [h5.1,h5.2]
  · right; right; right; right; right; constructor <;> linarith [h6.1,h6.2]

lemma reflect_bound (s a b c u v : ℝ) :
    len (fan s a b c u v) ≤ len (fan (-(s+u+2*b+v)) c b a v u) := by
  let F := fan (-(s+u+2*b+v)) c b a v u
  have h : fan s a b c u v ⊆ Neg.neg ⁻¹' F := by
    intro x hx
    change -x ∈ F
    simp only [F, fan,mem_union,mem_Icc] at *
    rcases hx with h1|h2|h3|h4|h5|h6
    · right; right; left; constructor <;> linarith [h1.1,h1.2]
    · right; left; constructor <;> linarith [h2.1,h2.2]
    · left; constructor <;> linarith [h3.1,h3.2]
    · right; right; right; right; left; constructor <;> linarith [h4.1,h4.2]
    · right; right; right; left; constructor <;> linarith [h5.1,h5.2]
    · right; right; right; right; right; constructor <;> linarith [h6.1,h6.2]
  have h' : volume (fan s a b c u v) ≤ volume (Neg.neg ⁻¹' F) := measure_mono h
  have hneg : volume (Neg.neg ⁻¹' F) = volume F := by
    simpa using Real.volume_preimage_mul_left (a := -1) (by norm_num) F
  rw [hneg] at h'
  exact ENNReal.toReal_mono (fan_finite ..).ne h'

lemma in_one {E : Set ℝ} {l r d : ℝ} (h : E ⊆ Icc l r)
    (hn : 0 ≤ d) (hd : r-l ≤ d) : len E ≤ d := by
  refine le_trans (measureReal_mono h measure_Icc_lt_top.ne) ?_
  rw [Real.volume_real_Icc]
  exact max_le hd hn

lemma in_two {E : Set ℝ} {l r l' r' d d' : ℝ} (h : E ⊆ Icc l r ∪ Icc l' r')
    (hn : 0 ≤ d) (hd : r-l ≤ d) (hn' : 0 ≤ d') (hd' : r'-l' ≤ d') :
    len E ≤ d+d' := by
  have f : volume (Icc l r ∪ Icc l' r') < ⊤ :=
    measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
  refine le_trans (measureReal_mono h f.ne) (le_trans (measureReal_union_le _ _) ?_)
  rw [Real.volume_real_Icc, Real.volume_real_Icc]
  exact add_le_add (max_le hd hn) (max_le hd' hn')

/-- If two single halos overlap, this t gives the right endpoint of one
replacement single halo of the same total mass. -/
lemma merge_shift {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : -(a+b)/2 ≤ u)
    (hu : u ≤ 0) :
    ∃ t : ℝ, 3*b/2 ≤ t ∧ u+2*b ≤ t ∧ t ≤ 2*b ∧ t ≤ u+2*b+a/2 := by
  exact ⟨max (3*b/2) (u+2*b),le_max_left ..,le_max_right ..,
    max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩

lemma pair_bound {s a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : -(a+b)/2 ≤ u) :
    len (pairFan s a b u) ≤ 11*(a+b)/4 := by
  by_cases hu : u ≤ 0
  · obtain ⟨t,ht1,ht2,ht3,ht4⟩ := merge_shift ha hb hl hu
    apply in_one (l := s+t-2*(a+b)) (r := s+t) _ (by linarith) (by linarith)
    intro x hx
    simp only [pairFan,mem_union,mem_Icc] at hx
    rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> constructor <;> linarith
  · let E := Icc (s+u-3*a/2) (s+3*b/2) ∩ Icc s (s+u)
    have e1 : len E ≤ 3*a/2 := by
      apply in_one (l := s+u-3*a/2) (r := s+u) _ (by linarith) (by linarith)
      exact fun _ hx => ⟨hx.1.1,hx.2.2⟩
    have e2 : len E ≤ 3*b/2 := by
      apply in_one (l := s) (r := s+3*b/2) _ (by linarith) (by linarith)
      exact fun _ hx => ⟨hx.2.1,hx.1.2⟩
    have sub : pairFan s a b u ⊆ Icc (s-2*a) s ∪ Icc (s+u) (s+u+2*b) ∪ E := by
      intro x hx
      rcases hx with hx|hx|hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · rcases le_total x s with k|k
        · exact Or.inl (Or.inl ⟨by linarith [hx.1],k⟩)
        rcases le_total (s+u) x with j|j
        · exact Or.inl (Or.inr ⟨j,by linarith [hx.2]⟩)
        exact Or.inr ⟨hx,k,j⟩
    have fe : volume E < ⊤ := measure_lt_top_mono inter_subset_right measure_Icc_lt_top
    have fin := measure_union_lt_top (measure_union_lt_top
      (measure_Icc_lt_top (μ := volume) (a := s-2*a) (b := s))
      (measure_Icc_lt_top (a := s+u) (b := s+u+2*b))) fe
    have bound := (measureReal_mono sub fin.ne).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (le_refl _)))
    rw [Real.volume_real_Icc_of_le (by linarith),
        Real.volume_real_Icc_of_le (by linarith)] at bound
    unfold len at *
    linarith

lemma merged_bound {s a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : -(a+b)/2 ≤ u) (hr : -(b+c)/2 ≤ v) (hu : u ≤ 0) :
    len (fan s a b c u v) ≤ 11*(a+b+c)/4 := by
  obtain ⟨t,ht1,ht2,ht3,ht4⟩ := merge_shift ha hb hl hu
  have H : fan s a b c u v ⊆ pairFan (s+t) (a+b) c (u+2*b+v-t) := by
    intro x hx
    simp only [fan, pairFan, mem_union, mem_Icc] at *
    rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; right; constructor <;> linarith
    · right; right; constructor <;> linarith
  exact (measureReal_mono H (pair_finite ..).ne).trans
    (pair_bound (add_nonneg ha hb) hc (by linarith))

end
end ThreeHalo

open Set MeasureTheory
namespace ThreeHalo
noncomputable section

/-- The extra pieces in the two gaps. Endpoints are immaterial. -/
def X (s a b c u v : ℝ) : Set ℝ :=
  Icc s (s+u) ∩ (Icc (s+u-3*a/2) (s+3*b/2) ∪
    Icc (s+u+2*b+v-3*(a+b)/2) (s+3*(b+c)/2))

def Y (s a b c u v : ℝ) : Set ℝ :=
  Icc (s+u+2*b) (s+u+2*b+v) ∩
    (Icc (s+u+2*b+v-3*b/2) (s+u+2*b+3*c/2) ∪
     Icc (s+u+2*b+v-3*(a+b)/2) (s+3*(b+c)/2))

lemma split_fan {s a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    len (fan s a b c u v) ≤ 2*a+2*b+2*c+len (X s a b c u v)+len (Y s a b c u v) := by
  let P := Icc (s-2*a) s
  let Q := Icc (s+u) (s+u+2*b)
  let R := Icc (s+u+2*b+v) (s+u+2*b+v+2*c)
  let U := X s a b c u v
  let V := Y s a b c u v
  have sub : fan s a b c u v ⊆ P ∪ Q ∪ R ∪ U ∪ V := by
    intro x hx
    rcases hx with z|z|z|z|z|z
    · exact Or.inl (Or.inl (Or.inl (Or.inl z)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr z)))
    · exact Or.inl (Or.inl (Or.inr z))
    · rcases le_total x s with j|j
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith [z.1],j⟩)))
      rcases le_total x (s+u) with k|k
      · exact Or.inl (Or.inr ⟨⟨j,k⟩,Or.inl z⟩)
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k,by linarith [z.2]⟩)))
    · rcases le_total x (s+u+2*b) with j|j
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith [z.1],j⟩)))
      rcases le_total x (s+u+2*b+v) with k|k
      · exact Or.inr ⟨⟨j,k⟩,Or.inl z⟩
      exact Or.inl (Or.inl (Or.inr ⟨k,by linarith [z.2]⟩))
    · rcases le_total x s with i|i
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith [z.1],i⟩)))
      rcases le_total x (s+u) with j|j
      · exact Or.inl (Or.inr ⟨⟨i,j⟩,Or.inr z⟩)
      rcases le_total x (s+u+2*b) with k|k
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j,k⟩)))
      rcases le_total x (s+u+2*b+v) with l|l
      · exact Or.inr ⟨⟨k,l⟩,Or.inr z⟩
      exact Or.inl (Or.inl (Or.inr ⟨l,by linarith [z.2]⟩))
  have fu : volume U < ⊤ := measure_lt_top_mono inter_subset_left measure_Icc_lt_top
  have fv : volume V < ⊤ := measure_lt_top_mono inter_subset_left measure_Icc_lt_top
  have fin : volume (P ∪ Q ∪ R ∪ U ∪ V) < ⊤ := measure_union_lt_top
    (measure_union_lt_top (measure_union_lt_top (measure_union_lt_top
      measure_Icc_lt_top measure_Icc_lt_top) measure_Icc_lt_top) fu) fv
  have pq : len (P ∪ Q) ≤ 2*a+2*b :=
    in_two (Subset.refl _) (by linarith) (by linarith) (by linarith) (by linarith)
  have r : len R ≤ 2*c :=
    in_one (Subset.refl _) (by linarith) (by linarith)
  have pqr := (measureReal_union_le (μ := volume) (P ∪ Q) R).trans (add_le_add pq r)
  have pqru := (measureReal_union_le (μ := volume) (P ∪ Q ∪ R) U).trans
    (add_le_add pqr (le_refl _))
  exact (measureReal_mono sub fin.ne).trans
    ((measureReal_union_le _ _).trans (add_le_add pqru (le_refl _)))

/-- A bookkeeping lemma. In a gap of width v, the two intervals arrive
from a neighboring pair and from the entire triple. -/
lemma gap_estimates {l a b c u v : ℝ} {E : Set ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cov : ∀ z ∈ E, (l ≤ z ∧ z ≤ l+v) ∧
      ((l+v-3*b/2 ≤ z ∧ z ≤ l+3*c/2) ∨
       (l+v-3*(a+b)/2 ≤ z ∧ z ≤ l+3*c/2-b/2-u))) :
    len E ≤ v ∧ len E ≤ 3*c/2 ∧
    ((3*c/2 ≤ b/2+u ∨ 3*(a+b+c)/2-b/2-u-v < 0) → len E ≤ 3*b/2) ∧
    ((b/2+u < 3*c/2 ∧ 0 ≤ 3*(a+b+c)/2-b/2-u-v) →
      len E ≤ 3*(a+b+c)/2-v ∧
      len E ≤ b+3*c/2-u ∧
      len E ≤ 3*(a+b+c)/2+b-u-v) := by
  refine ⟨in_one (l := l) (r := l+v) (fun z hz => (cov z hz).1) hv (by linarith), ?_, ?_, ?_⟩
  · apply in_one (l := l) (r := l+3*c/2) _ (by linarith) (by linarith)
    intro z hz
    rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩ <;> constructor <;> linarith
  · intro H
    rcases H with H|H
    · refine le_trans (in_two (l := l+v-3*b/2) (r := l+v) (l' := l) (r' := l)
        (d := 3*b/2) (d' := 0) ?_ (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith)
      intro z hz
      rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩
      · exact Or.inl ⟨i,zr⟩
      · exact Or.inr ⟨zl,by linarith⟩
    · apply in_one (l := l+v-3*b/2) (r := l+v) _ (by linarith) (by linarith)
      intro z hz
      rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩
      · exact ⟨i,zr⟩
      · exfalso; linarith
  · rintro ⟨hp,hm⟩
    refine ⟨?_,?_,?_⟩
    · apply in_one (l := l+v-3*(a+b)/2) (r := l+3*c/2) _ (by linarith) (by linarith)
      intro z hz
      rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩ <;> constructor <;> linarith
    · have z : len E ≤ 3*b/2 + (3*c/2-b/2-u) := by
        apply in_two (l := l+v-3*b/2) (r := l+v) (l' := l) (r' := l+3*c/2-b/2-u)
          _ (by linarith) (by linarith) (by linarith) (by linarith)
        intro z hz
        rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩
        · exact Or.inl ⟨i,zr⟩
        · exact Or.inr ⟨zl,j⟩
      linarith
    · have z : len E ≤ 3*b/2 + (3*(a+b+c)/2-b/2-u-v) := by
        apply in_two (l := l+v-3*b/2) (r := l+v)
          (l' := l+v-3*(a+b)/2) (r' := l+3*c/2-b/2-u)
          _ (by linarith) (by linarith) (by linarith) (by linarith)
        intro z hz
        rcases cov z hz with ⟨⟨zl,zr⟩,⟨i,j⟩|⟨i,j⟩⟩
        · exact Or.inl ⟨i,zr⟩
        · exact Or.inr ⟨i,j⟩
      linarith

end
end ThreeHalo

open Set MeasureTheory
namespace ThreeHalo
noncomputable section

lemma single_active {a b c u v x y : ℝ}
    (xu : x ≤ u) (yv : y ≤ v) (xa : x ≤ 3*a/2)
    (h1 : y ≤ 3*(a+b+c)/2-v) (h2 : y ≤ b+3*c/2-u)
    (h3 : y ≤ 3*(a+b+c)/2+b-u-v) :
    x+y ≤ 21*(a+b+c)/20 := by
  have i : y ≤ 3*(a+b+c)/4 := by linarith
  have j : x+y+x ≤ 3*(a+b+c)/2-b/2 := by linarith
  have k : x+y+y ≤ 3*(a+b+c)/2+b := by linarith
  linarith only [i,j,k]

lemma separated_bound {s a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    len (fan s a b c u v) ≤ 61*(a+b+c)/20 := by
  have rx := gap_estimates (l := -s-u) (E := Neg.neg ⁻¹' X s a b c u v) hc hb ha hv hu
    (by
      intro z hz
      change -z ∈ X s a b c u v at hz
      rcases hz with ⟨⟨i,j⟩,⟨k,l⟩|⟨k,l⟩⟩
      · refine ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith,by linarith⟩⟩
      · refine ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith,by linarith⟩⟩)
  have hneg : len (Neg.neg ⁻¹' X s a b c u v) = len (X s a b c u v) := by
    have H : volume (Neg.neg ⁻¹' X s a b c u v) = volume (X s a b c u v) := by
      simpa using Real.volume_preimage_mul_left (a := -1) (by norm_num) (X s a b c u v)
    simp only [len,measureReal_def,H]
  rw [hneg] at rx
  obtain ⟨xu,xa,xpass,xact⟩ := rx
  obtain ⟨yv,yc,ypass,yact⟩ := gap_estimates (l := s+u+2*b) (E := Y s a b c u v) ha hb hc hu hv
    (by
      intro z hz
      rcases hz with ⟨⟨i,j⟩,⟨k,l⟩|⟨k,l⟩⟩
      · exact ⟨⟨i,j⟩, Or.inl ⟨k,l⟩⟩
      · exact ⟨⟨i,j⟩, Or.inr ⟨k,by linarith⟩⟩)
  have base := split_fan (s := s) ha hb hc hu hv
  have bnd : len (X s a b c u v) + len (Y s a b c u v) ≤ 21*(a+b+c)/20 := by
    by_cases h1 : 3*a/2 ≤ b/2+v ∨ 3*(c+b+a)/2-b/2-v-u < 0
    · have xb := xpass h1
      by_cases h2 : 3*c/2 ≤ b/2+u ∨ 3*(a+b+c)/2-b/2-u-v < 0
      · have yb := ypass h2
        linarith only [xa,xb,yb,yc,ha,hb,hc]
      · push Not at h2
        obtain ⟨i,j,k⟩ := yact h2
        exact single_active xu yv xa i j k
    · push Not at h1
      obtain ⟨i,j,k⟩ := xact h1
      by_cases h2 : 3*c/2 ≤ b/2+u ∨ 3*(a+b+c)/2-b/2-u-v < 0
      · have res := single_active yv xu yc i j k
        linarith only [res]
      · push Not at h2
        obtain ⟨_,j',_⟩ := yact h2
        linarith only [j,j',xu,yv,ha,hb,hc]
  linarith only [base,bnd]

theorem fan_bound {s a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : -(a+b)/2 ≤ u) (hr : -(b+c)/2 ≤ v) :
    len (fan s a b c u v) ≤ 61*(a+b+c)/20 := by
  rcases le_total u 0 with hu|hu
  · linarith [merged_bound (s := s) ha hb hc hl hr hu]
  rcases le_total v 0 with hv|hv
  · refine le_trans (reflect_bound ..) ?_
    have hh := merged_bound (s := -(s+u+2*b+v)) hc hb ha (u := v) (v := u)
      (by linarith) (by linarith) hv
    linarith
  exact separated_bound ha hb hc hu hv

lemma bounded_halo {l d e f g h : ℝ}
    (a : l ≤ d) (b : e ≤ f) (c : g ≤ h) :
    volume (halo (three l d e f g h)) < ⊤ :=
  measure_lt_top_mono ((halo_candidates a b c).trans (to_fan ..)) (fan_finite ..)

/-- The main upper bound is for all ordered, disjoint intervals, including
empty ones. The halo uses the literal supremum over *all* positive radii. -/
theorem upper {l d e f g h : ℝ}
    (a : l ≤ d) (p : d ≤ e) (b : e ≤ f) (q : f ≤ g) (c : g ≤ h) :
    len (halo (three l d e f g h)) ≤ 61/20 * len (three l d e f g h) := by
  rw [three_len a p b q c]
  have s := (halo_candidates a b c).trans (to_fan ..)
  refine (measureReal_mono s (fan_finite ..).ne).trans ?_
  refine (fan_bound (sub_nonneg.mpr a) (sub_nonneg.mpr b) (sub_nonneg.mpr c)
    (by linarith) (by linarith)).trans ?_
  linarith

end
end ThreeHalo

open Set MeasureTheory
namespace ThreeHalo
noncomputable section

/-- The example in TheoremDB P2546, scaled by twenty. -/
def exampleSet : Set ℝ := three 0 4 15 21 44 54

lemma example_len : len exampleSet = 20 := by
  unfold exampleSet
  rw [three_len (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma block_suffices {S : Set ℝ} {x l d e f g h r : ℝ}
    (ha : l ≤ d) (hp : d ≤ e) (hb : e ≤ f) (hq : f ≤ g) (hc : g ≤ h)
    (hs : three l d e f g h ⊆ S) (hr : 0 < r)
    (hm : 2*r ≤ 3*((d-l)+(f-e)+(h-g))) (hl : x-r ≤ l) (hh : h ≤ x+r) :
    x ∈ halo S := by
  refine of_radius hr ?_
  have sub : three l d e f g h ⊆ S ∩ Ioc (x-r) (x+r) := by
    intro z hz
    refine ⟨hs hz,?_⟩
    rcases hz with (⟨h₁,h₂⟩|⟨h₁,h₂⟩)|⟨h₁,h₂⟩ <;> constructor <;> linarith
  have fin : volume (S ∩ Ioc (x-r) (x+r)) < ⊤ :=
    measure_lt_top_mono inter_subset_right measure_Ioc_lt_top
  have leq : len (three l d e f g h) ≤ len (S ∩ Ioc (x-r) (x+r)) :=
    measureReal_mono sub fin.ne
  rw [three_len ha hp hb hq hc] at leq
  linarith

lemma example_contains : Icc (-2:ℝ) 59 ⊆ halo exampleSet := by
  intro x hx
  obtain ⟨lo,hi⟩ := hx
  rcases le_total x 6 with u|u
  · apply block_suffices (l:=0) (d:=4) (e:=4) (f:=4) (g:=4) (h:=4) (r:=6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [exampleSet,three,Ioc_self,union_empty]
    exact fun _ hx => Or.inl (Or.inl hx)
  rcases le_total x 15 with v|v
  · apply block_suffices (l:=0) (d:=4) (e:=15) (f:=21) (g:=21) (h:=21) (r:=15)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [exampleSet,three,Ioc_self,union_empty]
    exact subset_union_left
  rcases le_total x 24 with w|w
  · apply block_suffices (l:=15) (d:=21) (e:=21) (f:=21) (g:=21) (h:=21) (r:=9)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [exampleSet,three,Ioc_self,union_empty]
    exact fun _ hx => Or.inl (Or.inr hx)
  rcases le_total x 30 with z|z
  · exact block_suffices (l:=0) (d:=4) (e:=15) (f:=21) (g:=44) (h:=54) (r:=30)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Subset.refl _)
        (by norm_num) (by norm_num) (by linarith) (by linarith)
  rcases le_total x 39 with t|t
  · apply block_suffices (l:=15) (d:=21) (e:=44) (f:=54) (g:=54) (h:=54) (r:=24)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [exampleSet,three,Ioc_self,union_empty]
    rintro _ (hi|hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · apply block_suffices (l:=44) (d:=54) (e:=54) (f:=54) (g:=54) (h:=54) (r:=15)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [exampleSet,three,Ioc_self,union_empty]
    exact subset_union_right

theorem example_exact : len (halo exampleSet) = 61 := by
  have leq : len (halo exampleSet) ≤ 61/20 * len exampleSet :=
    upper (l:=0) (d:=4) (e:=15) (f:=21) (g:=44) (h:=54)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [example_len] at leq
  have fin : volume (halo exampleSet) < ⊤ :=
    bounded_halo (l:=0) (d:=4) (e:=15) (f:=21) (g:=44) (h:=54)
      (by norm_num) (by norm_num) (by norm_num)
  have geq := measureReal_mono example_contains fin.ne
  rw [Real.volume_real_Icc_of_le (by norm_num)] at geq
  unfold len at *
  linarith

/-- Our formulation allows every null modification of an ordered union
of up to three bounded intervals. In particular it includes any endpoint choice. -/
def admissible (A : Set ℝ) : Prop :=
  0 < len A ∧ ∃ l d e f g h : ℝ, l ≤ d ∧ d ≤ e ∧ e ≤ f ∧ f ≤ g ∧ g ≤ h ∧
      A =ᵐ[volume] three l d e f g h

def ratios : Set ℝ := {v | ∃ A : Set ℝ, admissible A ∧ v = len (halo A) / len A}

lemma halo_ae {A B : Set ℝ} (h : A =ᵐ[volume] B) : halo A = halo B := by
  have H : avgs A = avgs B := by
    funext x
    have eq (r : ℝ) : len (A ∩ Ioc (x-r) (x+r)) = len (B ∩ Ioc (x-r) (x+r)) := by
      apply measureReal_congr
      filter_upwards [h] with z hz
      exact congrArg (fun p : Prop => p ∧ z ∈ Ioc (x-r) (x+r)) hz
    simp only [avgs, eq]
  unfold halo
  rw [H]

theorem sharp : IsGreatest ratios (61/20 : ℝ) := by
  constructor
  · refine ⟨exampleSet, ⟨by rw [example_len]; norm_num, 0,4,15,21,44,54,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      Filter.EventuallyEq.rfl⟩, ?_⟩
    rw [example_len,example_exact]
  · rintro v ⟨A,⟨hA,l,d,e,f,g,h,ha,hp,hb,hq,hc,H⟩,rfl⟩
    apply (div_le_iff₀ hA).2
    have ea : len A = len (three l d e f g h) := measureReal_congr H
    rw [ea,halo_ae H]
    exact upper ha hp hb hq hc

theorem exact_supremum : sSup ratios = (61/20 : ℝ) := sharp.csSup_eq

#print axioms ThreeHalo.sharp
#print axioms ThreeHalo.exact_supremum

end
end ThreeHalo
