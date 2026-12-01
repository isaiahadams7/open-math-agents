import OMAStatements.S_mo_298623
import Mathlib

-- Problem: Central extensions of Suzuki 2-groups
-- Upstream: formal-conjectures statements/mo-298623.lean:0 (declaration OMA.S_mo_298623.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Disproof: G = A(6, x^4) of order 4096 has two non-isomorphic extensions of order 8192.

namespace OMA.Sz

inductive K4 : Type
  | z | o | w | v
  deriving DecidableEq

namespace K4

instance : Fintype K4 where
  elems := {z, o, w, v}
  complete := by intro x; cases x <;> simp

def add : K4 → K4 → K4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, w => v
  | o, v => w
  | w, o => v
  | w, w => z
  | w, v => o
  | v, o => w
  | v, w => o
  | v, v => z

def mul : K4 → K4 → K4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | w, w => v
  | w, v => o
  | v, w => o
  | v, v => w

instance : Add K4 := ⟨add⟩
instance : Zero K4 := ⟨z⟩
instance : Neg K4 := ⟨fun x => x⟩
instance : Mul K4 := ⟨mul⟩
instance : One K4 := ⟨o⟩
instance : Sub K4 := ⟨fun a b => a + -b⟩

instance : CommRing K4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

def pi : K4 → ZMod 2
  | z => 0
  | o => 1
  | w => 0
  | v => 1

lemma pi_add : ∀ p q : K4, pi (p + q) = pi p + pi q := by decide

end K4

structure F64 : Type where
  x0 : K4
  x1 : K4
  x2 : K4
  deriving DecidableEq

namespace F64

def equiv : F64 ≃ K4 × K4 × K4 where
  toFun := fun a => (a.x0, a.x1, a.x2)
  invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun a => by cases a; rfl
  right_inv := fun _ => rfl

instance : Fintype F64 := Fintype.ofEquiv _ equiv.symm

lemma ext' {a b : F64} (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) (h2 : a.x2 = b.x2) : a = b := by
  cases a; cases b; simp_all

instance : Add F64 := ⟨fun a b => ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2⟩⟩
instance : Zero F64 := ⟨⟨0, 0, 0⟩⟩
instance : Neg F64 := ⟨fun a => ⟨-a.x0, -a.x1, -a.x2⟩⟩
instance : One F64 := ⟨⟨1, 0, 0⟩⟩
instance : Sub F64 := ⟨fun a b => a + -b⟩
instance : Mul F64 := ⟨fun a b =>
  ⟨a.x0 * b.x0 + K4.w * (a.x1 * b.x2 + a.x2 * b.x1),
   a.x0 * b.x1 + a.x1 * b.x0 + K4.w * (a.x2 * b.x2),
   a.x0 * b.x2 + a.x1 * b.x1 + a.x2 * b.x0⟩⟩

@[simp] lemma add_x0 (a b : F64) : (a + b).x0 = a.x0 + b.x0 := rfl
@[simp] lemma add_x1 (a b : F64) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] lemma add_x2 (a b : F64) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] lemma zero_x0 : (0 : F64).x0 = 0 := rfl
@[simp] lemma zero_x1 : (0 : F64).x1 = 0 := rfl
@[simp] lemma zero_x2 : (0 : F64).x2 = 0 := rfl
@[simp] lemma neg_x0 (a : F64) : (-a).x0 = -a.x0 := rfl
@[simp] lemma neg_x1 (a : F64) : (-a).x1 = -a.x1 := rfl
@[simp] lemma neg_x2 (a : F64) : (-a).x2 = -a.x2 := rfl
@[simp] lemma one_x0 : (1 : F64).x0 = 1 := rfl
@[simp] lemma one_x1 : (1 : F64).x1 = 0 := rfl
@[simp] lemma one_x2 : (1 : F64).x2 = 0 := rfl
@[simp] lemma mul_x0 (a b : F64) :
    (a * b).x0 = a.x0 * b.x0 + K4.w * (a.x1 * b.x2 + a.x2 * b.x1) := rfl
@[simp] lemma mul_x1 (a b : F64) :
    (a * b).x1 = a.x0 * b.x1 + a.x1 * b.x0 + K4.w * (a.x2 * b.x2) := rfl
@[simp] lemma mul_x2 (a b : F64) :
    (a * b).x2 = a.x0 * b.x2 + a.x1 * b.x1 + a.x2 * b.x0 := rfl

instance : CommRing F64 where
  add_assoc := by intros; apply ext' <;> simp <;> ring
  zero_add := by intros; apply ext' <;> simp
  add_zero := by intros; apply ext' <;> simp
  add_comm := by intros; apply ext' <;> simp <;> ring
  neg_add_cancel := by intros; apply ext' <;> simp
  mul_assoc := by intros; apply ext' <;> simp <;> ring
  one_mul := by intros; apply ext' <;> simp
  mul_one := by intros; apply ext' <;> simp
  left_distrib := by intros; apply ext' <;> simp <;> ring
  right_distrib := by intros; apply ext' <;> simp <;> ring
  zero_mul := by intros; apply ext' <;> simp
  mul_zero := by intros; apply ext' <;> simp
  mul_comm := by intros; apply ext' <;> simp <;> ring
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

def thFun (a : F64) : F64 := ⟨a.x0, K4.w * a.x1, K4.v * a.x2⟩

lemma thFun_mul : ∀ a b : F64, thFun (a * b) = thFun a * thFun b := by decide +kernel

def th : F64 →+* F64 where
  toFun := thFun
  map_one' := by decide
  map_mul' := thFun_mul
  map_zero' := by decide
  map_add' := by intro a b; apply ext' <;> simp [thFun] <;> ring

lemma th3 : ∀ a : F64, th (th (th a)) = a := by decide +kernel

def T : F64 →+ ZMod 2 where
  toFun := fun a => K4.pi a.x0
  map_zero' := rfl
  map_add' := fun a b => K4.pi_add _ _

lemma T_th (a : F64) : T (th a) = T a := rfl

lemma add_self : ∀ a : F64, a + a = 0 := by decide +kernel

end F64

open F64

/-- the cubic correction term -/
def psi {F : Type} [CommRing F] (θ : F →+* F) (a a' : F) : F :=
  θ (θ a) * a * θ a' + a * θ (θ a') * θ a' - θ a * θ (θ a') * a' - θ a * a * θ (θ a')

lemma cocycle {F A : Type} [CommRing F] [AddCommGroup A] (θ : F →+* F)
    (hθ : ∀ x, θ (θ (θ x)) = x) (T : F →+ A) (hT : ∀ x, T (θ x) = T x) (l : F)
    (hl : l + θ l + θ (θ l) = 0) (a a' a'' b b' : F) :
    T (l * (3 * b * θ (θ a') + psi θ a a'))
      + T (l * (3 * (b + b' + a * θ a') * θ (θ a'') + psi θ (a + a') a''))
    = T (l * (3 * b' * θ (θ a'') + psi θ a' a''))
      + T (l * (3 * b * θ (θ (a' + a'')) + psi θ a (a' + a''))) := by
  have key : (l * (3 * b * θ (θ a') + psi θ a a')
      + l * (3 * (b + b' + a * θ a') * θ (θ a'') + psi θ (a + a') a''))
      - (l * (3 * b' * θ (θ a'') + psi θ a' a'')
      + l * (3 * b * θ (θ (a' + a'')) + psi θ a (a' + a'')))
      = l * (a * θ a' * θ (θ a'')) + θ (θ (θ l * (a * θ a' * θ (θ a''))))
        + θ (θ (θ l) * (a * θ a' * θ (θ a''))) := by
    simp only [psi, map_add, map_mul, hθ]
    ring
  have h2 : T (l * (a * θ a' * θ (θ a'')) + θ (θ (θ l * (a * θ a' * θ (θ a''))))
        + θ (θ (θ l) * (a * θ a' * θ (θ a'')))) = 0 := by
    rw [map_add, map_add, hT, hT, hT, ← map_add, ← map_add, ← add_mul, ← add_mul, hl,
      zero_mul, map_zero]
  rw [← key] at h2
  rw [map_sub, map_add, map_add] at h2
  exact sub_eq_zero.mp h2


-- The Suzuki group G = A(6, x^4)

structure G : Type where
  a : F64
  b : F64
  deriving DecidableEq

namespace G

lemma ext' {x y : G} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Mul G := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a * th y.a⟩⟩
instance : One G := ⟨⟨0, 0⟩⟩
instance : Inv G := ⟨fun x => ⟨-x.a, -x.b + x.a * th x.a⟩⟩

lemma mul_a0 (x y : G) : (x * y).a = x.a + y.a := rfl
lemma mul_b0 (x y : G) : (x * y).b = x.b + y.b + x.a * th y.a := rfl
lemma one_a0 : (1 : G).a = 0 := rfl
lemma one_b0 : (1 : G).b = 0 := rfl
lemma inv_a0 (x : G) : (x⁻¹).a = -x.a := rfl
lemma inv_b0 (x : G) : (x⁻¹).b = -x.b + x.a * th x.a := rfl

instance : Group G := Group.ofLeftAxioms
  (by intro x y z; apply ext' <;> simp only [mul_a0, mul_b0, map_add] <;> ring)
  (by intro x; apply ext' <;> simp [mul_a0, mul_b0, one_a0, one_b0])
  (by intro x; apply ext' <;> simp only [mul_a0, mul_b0, one_a0, one_b0, inv_a0, inv_b0] <;> ring)

@[simp] lemma mul_a (x y : G) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : G) : (x * y).b = x.b + y.b + x.a * th y.a := rfl
@[simp] lemma one_a : (1 : G).a = 0 := rfl
@[simp] lemma one_b : (1 : G).b = 0 := rfl

def equivProd : G ≃ F64 × F64 where
  toFun := fun x => (x.a, x.b)
  invFun := fun p => ⟨p.1, p.2⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance : Fintype G := Fintype.ofEquiv _ equivProd.symm

end G

lemma card_K4 : Nat.card K4 = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma card_F64 : Nat.card F64 = 64 := by
  rw [Nat.card_congr F64.equiv, Nat.card_prod, Nat.card_prod, card_K4]

lemma card_G : Nat.card G = 4096 := by
  rw [Nat.card_congr G.equivProd, Nat.card_prod, card_F64]

def gg : F64 := ⟨K4.o, K4.z, K4.o⟩
def hh : F64 := ⟨K4.v, K4.o, K4.v⟩
def uu : F64 := gg * th gg
def tt : F64 := ⟨K4.z, K4.o, K4.z⟩
def tt2 : F64 := ⟨K4.z, K4.z, K4.o⟩

lemma gh1 : gg * hh = 1 := by decide +kernel
lemma D1 : ∀ a : F64, a ≠ 0 → gg * a * th a ≠ a * th (gg * a) := by decide +kernel
lemma D2 : ∀ β : F64, β ≠ 0 → ∃ k : Fin 63, uu ^ (k : ℕ) = β := by decide +kernel
lemma D2u : uu ^ 63 = 1 := by decide +kernel
lemma D4 : ∀ a : F64, a * th a = 0 → a = 0 := by decide +kernel

namespace G

lemma mem_center_iff (x : G) : x ∈ Subgroup.center G ↔ x.a = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    by_contra ha
    have h1 := congrArg G.b (h ⟨gg * x.a, 0⟩)
    simp only [mul_b] at h1
    exact D1 x.a ha (by linear_combination h1)
  · intro h g
    apply ext' <;> simp [h] <;> ring

def centerEquiv : Subgroup.center G ≃ F64 where
  toFun := fun x => x.1.b
  invFun := fun b => ⟨⟨0, b⟩, (mem_center_iff _).mpr rfl⟩
  left_inv := fun x => by
    apply Subtype.ext
    apply ext'
    · exact ((mem_center_iff _).mp x.2).symm
    · rfl
  right_inv := fun _ => rfl

def tau (g h : F64) (hgh : g * h = 1) : G ≃* G where
  toFun := fun x => ⟨g * x.a, g * th g * x.b⟩
  invFun := fun x => ⟨h * x.a, h * th h * x.b⟩
  left_inv := fun x => by
    have e2 : th h * th g = 1 := by rw [← map_mul, mul_comm, hgh, map_one]
    apply ext'
    · show h * (g * x.a) = x.a
      linear_combination x.a * hgh
    · show h * th h * (g * th g * x.b) = x.b
      linear_combination x.b * th h * th g * hgh + x.b * e2
  right_inv := fun x => by
    have e2 : th g * th h = 1 := by rw [← map_mul, hgh, map_one]
    apply ext'
    · show g * (h * x.a) = x.a
      linear_combination x.a * hgh
    · show g * th g * (h * th h * x.b) = x.b
      linear_combination x.b * th g * th h * hgh + x.b * e2
  map_mul' := fun x y => by
    apply ext'
    · show g * (x.a + y.a) = g * x.a + g * y.a
      ring
    · show g * th g * (x.b + y.b + x.a * th y.a)
        = g * th g * x.b + g * th g * y.b + g * x.a * th (g * y.a)
      rw [map_mul]; ring

def τ : MulAut G := tau gg hh gh1

lemma tau_apply (x : G) : τ x = ⟨gg * x.a, uu * x.b⟩ := rfl

lemma tau_pow (k : ℕ) : ∀ x : G, (τ ^ k) x = ⟨gg ^ k * x.a, uu ^ k * x.b⟩ := by
  induction k with
  | zero => intro x; apply ext' <;> simp
  | succ k ih =>
    intro x
    rw [pow_succ, MulAut.mul_apply, ih, tau_apply]
    apply ext'
    · show gg ^ k * (gg * x.a) = gg ^ (k + 1) * x.a
      ring
    · show uu ^ k * (uu * x.b) = uu ^ (k + 1) * x.b
      ring

lemma of_order2 (x : G) (h : orderOf x = 2) : x.a = 0 ∧ x.b ≠ 0 := by
  have h2 : x ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one x
  rw [pow_two] at h2
  have hb := congrArg G.b h2
  simp only [mul_b, one_b] at hb
  have ha : x.a = 0 := D4 _ (by linear_combination hb - F64.add_self x.b)
  refine ⟨ha, ?_⟩
  intro hb0
  have h1 : x = 1 := ext' ha hb0
  rw [h1, orderOf_one] at h
  exact absurd h (by norm_num)

lemma suzuki : OMA.S_mo_298623.SuzukiTypeA G := by
  refine ⟨IsPGroup.of_card (n := 12) card_G, ⟨⟨1, 0⟩, ⟨tt, 0⟩, by decide +kernel⟩,
    ⟨⟨0, 1⟩, ⟨0, tt⟩, by decide +kernel, ?_, ?_⟩, ⟨Subgroup.zpowers τ, ?_, ?_⟩, ?_⟩
  · exact orderOf_eq_prime (by rw [pow_two]; decide +kernel) (by decide +kernel)
  · exact orderOf_eq_prime (by rw [pow_two]; decide +kernel) (by decide +kernel)
  · apply Group.isSolvable_of_comm
    intro a b
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
    apply Subtype.ext
    show (a : MulAut G) * (b : MulAut G) = (b : MulAut G) * (a : MulAut G)
    rw [← hi, ← hj]
    exact (Commute.zpow_zpow_self τ i j).eq
  · intro a b ha hb
    obtain ⟨ha0, hab⟩ := of_order2 a ha
    obtain ⟨hb0, hbb⟩ := of_order2 b hb
    obtain ⟨i, hi⟩ := D2 a.b hab
    obtain ⟨j, hj⟩ := D2 b.b hbb
    refine ⟨⟨τ ^ ((j : ℕ) + (63 - (i : ℕ))), Subgroup.pow_mem _ (Subgroup.mem_zpowers τ) _⟩, ?_⟩
    show (τ ^ ((j : ℕ) + (63 - (i : ℕ)))) a = b
    rw [tau_pow]
    apply ext'
    · show gg ^ ((j : ℕ) + (63 - (i : ℕ))) * a.a = b.a
      rw [ha0, hb0, mul_zero]
    · show uu ^ ((j : ℕ) + (63 - (i : ℕ))) * a.b = b.b
      have hi' : (i : ℕ) < 63 := i.2
      have e : (j : ℕ) + (63 - (i : ℕ)) + (i : ℕ) = (j : ℕ) + 63 := by omega
      rw [← hi, ← hj, ← pow_add, e, pow_add, D2u, mul_one]
  · rw [card_G, Nat.card_congr centerEquiv, card_F64]; norm_num

end G

-- The central extensions

def L (m : F64) : F64 := m - th m

lemma hL (m : F64) : L m + th (L m) + th (th (L m)) = 0 := by
  simp only [L, map_sub, th3]; ring

structure PG (m : F64) : Type where
  a : F64
  b : F64
  c : ZMod 2

namespace PG

variable {m : F64}

lemma ext' {x y : PG m} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Mul (PG m) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a * th y.a,
  x.c + y.c + T (L m * (3 * x.b * th (th y.a) + psi th x.a y.a))⟩⟩
instance : One (PG m) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (PG m) := ⟨fun x => ⟨-x.a, -x.b + x.a * th x.a,
  -x.c - T (L m * (3 * (-x.b + x.a * th x.a) * th (th x.a) + psi th (-x.a) x.a))⟩⟩

lemma mul_a0 (x y : PG m) : (x * y).a = x.a + y.a := rfl
lemma mul_b0 (x y : PG m) : (x * y).b = x.b + y.b + x.a * th y.a := rfl
lemma mul_c0 (x y : PG m) : (x * y).c
    = x.c + y.c + T (L m * (3 * x.b * th (th y.a) + psi th x.a y.a)) := rfl
lemma one_a0 : (1 : PG m).a = 0 := rfl
lemma one_b0 : (1 : PG m).b = 0 := rfl
lemma one_c0 : (1 : PG m).c = 0 := rfl
lemma inv_a0 (x : PG m) : (x⁻¹).a = -x.a := rfl
lemma inv_b0 (x : PG m) : (x⁻¹).b = -x.b + x.a * th x.a := rfl
lemma inv_c0 (x : PG m) : (x⁻¹).c
    = -x.c - T (L m * (3 * (-x.b + x.a * th x.a) * th (th x.a) + psi th (-x.a) x.a)) := rfl

lemma psi_zero_left (a : F64) : psi th 0 a = 0 := by simp [psi]
lemma psi_zero_right (a : F64) : psi th a 0 = 0 := by simp [psi]

instance : Group (PG m) := Group.ofLeftAxioms
  (by
    intro x y z
    apply ext'
    · simp only [mul_a0]; ring
    · simp only [mul_a0, mul_b0, map_add]; ring
    · have := cocycle th th3 T T_th (L m) (hL m) x.a y.a z.a x.b y.b
      simp only [mul_a0, mul_b0, mul_c0]
      linear_combination this)
  (by
    intro x
    apply ext'
    · simp [mul_a0, one_a0]
    · simp [mul_b0, one_a0, one_b0]
    · simp [mul_c0, one_a0, one_b0, one_c0, psi_zero_left])
  (by
    intro x
    apply ext'
    · simp [mul_a0, one_a0, inv_a0]
    · simp only [mul_b0, one_b0, inv_a0, inv_b0]; ring
    · simp only [mul_c0, one_c0, inv_a0, inv_b0, inv_c0]; ring)

@[simp] lemma mul_a (x y : PG m) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : PG m) : (x * y).b = x.b + y.b + x.a * th y.a := rfl
lemma mul_c (x y : PG m) : (x * y).c
    = x.c + y.c + T (L m * (3 * x.b * th (th y.a) + psi th x.a y.a)) := rfl
@[simp] lemma one_a : (1 : PG m).a = 0 := rfl
@[simp] lemma one_b : (1 : PG m).b = 0 := rfl
@[simp] lemma one_c : (1 : PG m).c = 0 := rfl
@[simp] lemma inv_a (x : PG m) : (x⁻¹).a = -x.a := rfl
@[simp] lemma inv_b (x : PG m) : (x⁻¹).b = -x.b + x.a * th x.a := rfl

def equivProd : PG m ≃ F64 × F64 × ZMod 2 where
  toFun := fun x => (x.a, x.b, x.c)
  invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance : Finite (PG m) := Finite.of_equiv _ (equivProd (m := m)).symm

lemma card_PG : Nat.card (PG m) = 2 ^ 13 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, card_F64, Nat.card_zmod]; norm_num

lemma pgroup : IsPGroup 2 (PG m) := IsPGroup.of_card (n := 13) card_PG

/-- nondegeneracy of the commutator pairing -/
def ND (m : F64) : Prop := ∀ b : F64, b ≠ 0 → ∃ a' : F64, T (L m * (3 * b * th (th a'))) ≠ 0

/-- an element with trivial a-part commutes with y iff the pairing vanishes -/
lemma comm0 (u y : PG m) (hu : u.a = 0) :
    u * y = y * u ↔ T (L m * (3 * u.b * th (th y.a))) = 0 := by
  have hc1 : (u * y).c = u.c + y.c + T (L m * (3 * u.b * th (th y.a))) := by
    rw [mul_c, hu, psi_zero_left, add_zero]
  have hc2 : (y * u).c = y.c + u.c := by
    rw [mul_c, hu, psi_zero_right]; simp
  constructor
  · intro e
    have e' := congrArg PG.c e
    linear_combination e' + hc2 - hc1
  · intro h
    apply ext'
    · simp only [mul_a]; ring
    · simp only [mul_b, hu, map_zero]; ring
    · rw [hc1, hc2, h]; ring

lemma mem_center_iff (hnd : ND m) (x : PG m) :
    x ∈ Subgroup.center (PG m) ↔ x.a = 0 ∧ x.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have ha : x.a = 0 := by
      by_contra ha
      have h1 := congrArg PG.b (h ⟨gg * x.a, 0, 0⟩)
      simp only [mul_b] at h1
      exact D1 x.a ha (by linear_combination h1)
    refine ⟨ha, ?_⟩
    by_contra hb
    obtain ⟨a', ha'⟩ := hnd x.b hb
    exact ha' ((comm0 x ⟨a', 0, 0⟩ ha).mp (h ⟨a', 0, 0⟩).symm)
  · rintro ⟨ha, hb⟩ g
    refine ((comm0 x g ha).mpr ?_).symm
    rw [hb]; simp

lemma card_center (hnd : ND m) : Nat.card (Subgroup.center (PG m)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨⟨0, 0, 0⟩, (mem_center_iff hnd _).mpr ⟨rfl, rfl⟩⟩,
    ⟨⟨0, 0, 1⟩, (mem_center_iff hnd _).mpr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · intro h
    have h01 : (0 : ZMod 2) = 1 := congrArg (fun x : Subgroup.center (PG m) => x.1.c) h
    exact absurd h01 (by decide)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨ha, hb⟩ := (mem_center_iff hnd x.1).mp x.2
    have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hc x.1.c with h | h
    · left; apply Subtype.ext; exact ext' ha hb h
    · right; apply Subtype.ext; exact ext' ha hb h

def proj : PG m →* G where
  toFun := fun x => ⟨x.a, x.b⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl

lemma proj_surj : Function.Surjective (proj : PG m →* G) := fun g => ⟨⟨g.a, g.b, 0⟩, rfl⟩

lemma ker_eq (hnd : ND m) : Subgroup.center (PG m) = (proj : PG m →* G).ker := by
  ext x
  rw [mem_center_iff hnd, MonoidHom.mem_ker]
  constructor
  · rintro ⟨ha, hb⟩; exact G.ext' ha hb
  · intro h; exact ⟨congrArg G.a h, congrArg G.b h⟩

lemma quot_nonempty (hnd : ND m) : Nonempty ((PG m ⧸ Subgroup.center (PG m)) ≃* G) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (ker_eq hnd)).trans
    (QuotientGroup.quotientKerEquivOfSurjective proj proj_surj)⟩

end PG

-- The distinguishing sentence

def Psi (M : Type) [Group M] (x y : M) : Prop :=
  ∀ w : M, (x * w * x⁻¹ * w⁻¹) * y = y * (x * w * x⁻¹ * w⁻¹)

def S (M : Type) [Group M] : Prop :=
  ∃ x y z : M, x * x ≠ 1 ∧ y * y ≠ 1 ∧ z * z ≠ 1 ∧ Psi M x y ∧ Psi M y z ∧ Psi M z x

lemma Psi_map {M N : Type} [Group M] [Group N] (e : M ≃* N) {x y : M} (h : Psi M x y) :
    Psi N (e x) (e y) := by
  intro w
  have h1 := congrArg e (h (e.symm w))
  simpa using h1

lemma S_map {M N : Type} [Group M] [Group N] (e : M ≃* N) : S M → S N := by
  rintro ⟨x, y, z, hx, hy, hz, h1, h2, h3⟩
  refine ⟨e x, e y, e z, ?_, ?_, ?_, Psi_map e h1, Psi_map e h2, Psi_map e h3⟩
  · intro h; exact hx (e.injective (by rw [map_mul, map_one]; exact h))
  · intro h; exact hy (e.injective (by rw [map_mul, map_one]; exact h))
  · intro h; exact hz (e.injective (by rw [map_mul, map_one]; exact h))

abbrev Rel (m a ay : F64) : Prop :=
  ∀ a' : F64, T (L m * (3 * (a * th a' - a' * th a) * th (th ay))) = 0

namespace PG

variable {m : F64}

lemma comm_a (x w : PG m) : (x * w * x⁻¹ * w⁻¹).a = 0 := by
  simp only [mul_a, inv_a]; ring

lemma comm_b (x w : PG m) : (x * w * x⁻¹ * w⁻¹).b = x.a * th w.a - w.a * th x.a := by
  simp only [mul_a, mul_b, inv_a, inv_b, map_neg]; ring

lemma Psi_iff (x y : PG m) : Psi (PG m) x y ↔ Rel m x.a y.a := by
  constructor
  · intro h a'
    have h1 := (comm0 _ y (comm_a x ⟨a', 0, 0⟩)).mp (h ⟨a', 0, 0⟩)
    rwa [comm_b] at h1
  · intro h w
    rw [comm0 _ y (comm_a x w), comm_b]
    exact h w.a

lemma sq_ne (x : PG m) (h : x.a * th x.a ≠ 0) : x * x ≠ 1 := by
  intro e
  apply h
  have e' := congrArg PG.b e
  simp only [mul_b, one_b] at e'
  linear_combination e' - F64.add_self x.b

lemma a_ne (x : PG m) (h : x * x ≠ 1) : x.a ≠ 0 := by
  intro h0
  apply h
  apply ext'
  · simp [h0]
  · simp [h0, F64.add_self]
  · rw [mul_c, h0, psi_zero_left]
    simp [CharTwo.add_self_eq_zero]

end PG

def mA : F64 := ⟨K4.z, K4.w, K4.v⟩
def mB : F64 := ⟨K4.z, K4.w, K4.z⟩

lemma ndA : PG.ND mA := by unfold PG.ND; decide +kernel
lemma ndB : PG.ND mB := by unfold PG.ND; decide +kernel

lemma S_B : S (PG mB) := by
  refine ⟨⟨tt2, 0, 0⟩, ⟨tt, 0, 0⟩, ⟨1, 0, 0⟩, PG.sq_ne _ (by decide +kernel),
    PG.sq_ne _ (by decide +kernel), PG.sq_ne _ (by decide +kernel),
    (PG.Psi_iff _ _).mpr ?_, (PG.Psi_iff _ _).mpr ?_, (PG.Psi_iff _ _).mpr ?_⟩
  · show Rel mB tt2 tt
    decide +kernel
  · show Rel mB tt 1
    decide +kernel
  · show Rel mB 1 tt2
    decide +kernel

lemma D5 : ∀ a b : F64, a ≠ 0 → b ≠ 0 → Rel mA a b →
    ∀ c : F64, c ≠ 0 → Rel mA b c → Rel mA c a → False := by
  decide +kernel

lemma notS_A : ¬ S (PG mA) := by
  rintro ⟨x, y, z, hx, hy, hz, h1, h2, h3⟩
  exact D5 x.a y.a (PG.a_ne x hx) (PG.a_ne y hy) ((PG.Psi_iff _ _).mp h1) z.a (PG.a_ne z hz)
    ((PG.Psi_iff _ _).mp h2) ((PG.Psi_iff _ _).mp h3)

end OMA.Sz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.Sz.G (OMA.Sz.PG OMA.Sz.mA) (OMA.Sz.PG OMA.Sz.mB) OMA.Sz.G.suzuki
    OMA.Sz.PG.pgroup OMA.Sz.PG.pgroup (OMA.Sz.PG.card_center OMA.Sz.ndA)
    (OMA.Sz.PG.card_center OMA.Sz.ndB) (OMA.Sz.PG.quot_nonempty OMA.Sz.ndA)
    (OMA.Sz.PG.quot_nonempty OMA.Sz.ndB)
  exact OMA.Sz.notS_A (OMA.Sz.S_map e.symm OMA.Sz.S_B)
