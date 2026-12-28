"""Exercise the pinned Draft 2020-12 validator before any SOC fixtures land."""

import unittest

from scripts.soc_contracts import SCHEMA_BY_ID, SchemaRegistry


class SchemaRegistryTests(unittest.TestCase):
    def test_all_six_contracts_load_and_reject_missing_fields(self):
        registry = SchemaRegistry()
        self.assertEqual(len(SCHEMA_BY_ID), 6)
        for uri in SCHEMA_BY_ID:
            with self.subTest(schema=uri):
                errors = registry.validate_schema({"schema": uri})
                self.assertIn("SCHEMA_VIOLATION", {error["code"] for error in errors})
