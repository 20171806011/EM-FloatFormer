"""Optional verifier tests only: ephemeral keys, no trust installation or service I/O."""
from dataclasses import asdict
import unittest
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from .admission import FIXTURE, Reject
from .test_admission import sample
from .timeline import encode
from . import web


class LocalOnly:
    def __init__(self):
        self.keys = (Ed25519PrivateKey.generate(),Ed25519PrivateKey.generate())
        self.roots = tuple(k.public_key().public_bytes_raw() for k in self.keys)
        self.b = sample()
        self.manifest_sha256 = self.b.code_sha256
        self.authorized_account = self.b.account
        self.allocation = self.b.allocation
        self.ledger = self.b.ledger
        self.approved_envelope = FIXTURE
        self.saved = None
        self.replay = False
        self.tamper = False

    def observe(self, query):
        record = dict(binding=asdict(self.b), envelope=asdict(FIXTURE), pre_create_time_s=1002,
                      execution_lock=True, bundle_and_source_attested=True, native_software_attested=True,
                      page_reservations_s={"1":1})
        b = encode(dict(query=query,record=record))
        if not self.replay:
            self.saved = tuple(k.sign(b) for k in self.keys)
        if self.tamper:
            record["envelope"]["ceiling"] *= 2
        return record,self.saved


class SignatureTests(unittest.TestCase):
    def setUp(self):
        self.dep = LocalOnly()

    def test_verified_math_still_not_authorization(self):
        s,_,_ = web._get_session(self.dep)
        self.assertTrue(s.cost.order_max < FIXTURE.ceiling)
        self.assertIsNone(web._reviewed_deployment())
        with self.assertRaisesRegex(Reject,"no protected deployment"):
            web._native(self.dep,lambda *_:True,lambda _:True)

    def test_fresh_nonce_blocks_local_replay(self):
        web._get_session(self.dep)
        self.dep.replay = True
        with self.assertRaises(InvalidSignature):
            web._get_session(self.dep)

    def test_edit_after_signature_rejected(self):
        self.dep.tamper = True
        with self.assertRaises(InvalidSignature):
            web._get_session(self.dep)

    def test_independent_pins_required(self):
        for keys in [(self.dep.roots[0],)*2, (bytes(32),), None]:
            with self.assertRaises(Reject):
                web._co_signed(keys,(bytes(64),)*2,b"record")
        self.dep.roots = tuple(reversed(self.dep.roots))
        with self.assertRaises(InvalidSignature):
            web._get_session(self.dep)

    def test_implicit_expansion_rejected(self):
        self.dep.approved_pages = (1,4,8,16)
        with self.assertRaises(Reject):
            web._get_session(self.dep)

    def test_scope_mismatch(self):
        self.dep.authorized_account = "another"
        with self.assertRaises(Reject):
            web._get_session(self.dep)


if __name__ == "__main__":
    unittest.main()
